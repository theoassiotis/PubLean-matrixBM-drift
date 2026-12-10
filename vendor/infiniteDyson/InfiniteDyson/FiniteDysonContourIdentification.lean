module

public import InfiniteDyson.FiniteCanonicalEmbedding
public import InfiniteDyson.FiniteLagrangeDeterminant
public import InfiniteDyson.ContourKernelConvergence
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Fixed-contour identification for distinct finite real roots, toward
Assiotis–Li, arXiv:2609.26386v1, Lemma 2.20 and Proposition 2.21.
The contour geometry used below is recorded explicitly with each theorem. -/

@[expose] public section

open Filter Finset Set MeasureTheory Polynomial
open scoped BigOperators Topology Interval ENNReal

namespace InfiniteDyson

noncomputable section

/-- The finite Lagrange weight, with arbitrary finite labels. -/
def finiteLagrangeWeight {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → ℂ) (i : ι) (w : ℂ) : ℂ :=
  ∏ j ∈ S.erase i, (w - a j) / (a i - a j)

private theorem prod_erase_eq_prod_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (i : ι) :
    (∏ j ∈ univ.erase i, f j) = ∏ j, if j = i then 1 else f j := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [ite_true, mul_one]
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

private theorem lagrangeWeight_eq_prod_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (i : ι) (w : ℂ) :
    finiteLagrangeWeight univ a i w = ∏ j, if j = i then 1 else (w - a j) / (a i - a j) :=
  prod_erase_eq_prod_ite _ i

/-- The exact algebraic partial-fraction identity behind the finite residues.
It includes the pole at `w`, whose coefficient is minus one. Zero nodes are
allowed; only distinctness and exclusion of poles from `z` are required. -/
theorem finite_cauchy_partial_fractions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (ha : Function.Injective a) (z w : ℂ)
    (hz : ∀ i, z ≠ a i) (hzw : z ≠ w) :
    (w - z)⁻¹ * (∏ i, (w - a i) / (z - a i)) =
      (∑ i, finiteLagrangeWeight univ a i w / (z - a i)) - (z - w)⁻¹ := by
  let a' : Option ι → ℂ := fun i => match i with | none => z | some j => a j
  have ha' : Function.Injective a' := by
    intro i j hij
    cases i <;> cases j
    · rfl
    · exact False.elim (hz _ hij)
    · exact False.elim (hz _ hij.symm)
    · exact congrArg some (ha hij)
  have hsum := congrArg (fun p : ℂ[X] => p.eval w)
    (Lagrange.sum_basis (s := (univ : Finset (Option ι))) ha'.injOn ⟨none, mem_univ _⟩)
  have heval (i : Option ι) :
      (Lagrange.basis univ a' i).eval w = finiteLagrangeWeight univ a' i w := by
    unfold Lagrange.basis finiteLagrangeWeight
    rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one, heval] at hsum
  simp only [lagrangeWeight_eq_prod_ite, Fintype.sum_option, Fintype.prod_option,
    Option.some.injEq, Option.some_ne_none, reduceCtorEq, ite_true, ite_false, a'] at hsum
  have hsome (i : ι) :
      (∏ j, if j = i then (1 : ℂ) else (w - a j) / (a i - a j)) =
        finiteLagrangeWeight univ a i w := (lagrangeWeight_eq_prod_ite a i w).symm
  simp only [hsome] at hsum
  have hdiv : ∀ i, (w - z) / (a i - z) * finiteLagrangeWeight univ a i w =
      -(w - z) * (finiteLagrangeWeight univ a i w / (z - a i)) := by
    intro i
    rw [show a i - z = -(z - a i) by ring, div_neg]
    ring
  simp only [hdiv, ← Finset.mul_sum] at hsum
  have hzwn : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
  rw [show z - w = -(w - z) by ring, inv_neg, sub_neg_eq_add]
  field_simp [hzwn]
  linear_combination hsum

/-- Oriented affine complex segment, parameterized on `[0,1]`. -/
def finiteContourSegment (a b : ℂ) (r : ℝ) : ℂ := a + (r : ℂ) * (b - a)

def finiteContourSegmentIntegral (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ r in (0 : ℝ)..1, (b - a) * f (finiteContourSegment a b r)

private theorem finiteContourSegment_re (a b : ℂ) (r : ℝ) :
    (finiteContourSegment a b r).re = (1 - r) * a.re + r * b.re := by
  simp only [finiteContourSegment, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
  ring

private theorem finiteContourSegment_im (a b : ℂ) (r : ℝ) :
    (finiteContourSegment a b r).im = (1 - r) * a.im + r * b.im := by
  simp only [finiteContourSegment, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
  ring

/-- Fundamental theorem on one actual oriented affine segment. -/
theorem finiteContourSegmentIntegral_eq_sub {f F : ℂ → ℂ} (a b : ℂ)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt F (f (finiteContourSegment a b r))
      (finiteContourSegment a b r))
    (hf : ContinuousOn (fun r : ℝ => f (finiteContourSegment a b r)) (Icc 0 1)) :
    finiteContourSegmentIntegral f a b = F b - F a := by
  have hder (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun r : ℝ => F (finiteContourSegment a b r))
        ((b - a) * f (finiteContourSegment a b r)) r := by
    have hr' : r ∈ Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hr
    have haff := (((hasDerivAt_id (r : ℂ)).mul_const (b - a)).const_add a)
    have hh := (hF r hr').comp (r : ℂ) haff
    simpa only [finiteContourSegment, Function.comp_def, id_eq, mul_one, mul_comm] using hh.comp_ofReal
  have hi : IntervalIntegrable (fun r : ℝ => (b - a) * f (finiteContourSegment a b r)) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_const.mul hf)
  simpa only [finiteContourSegmentIntegral, finiteContourSegment, Complex.ofReal_one,
    Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi

/-- The entire divided difference has a checked global primitive. -/
theorem exists_entire_divided_difference_primitive {F : ℂ → ℂ} (hF : Differentiable ℂ F) (ζ : ℂ) :
    ∃ G : ℂ → ℂ, ∀ z, HasDerivAt G (dslope F ζ z) z := by
  have hd : Differentiable ℂ (dslope F ζ) := by
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope (Filter.univ_mem : (univ : Set ℂ) ∈ 𝓝 ζ)).mpr hF.differentiableOn
  obtain ⟨G, hG⟩ := hd.isExactOn_univ
  exact ⟨G, fun z => hG z (mem_univ z)⟩

/-- A logarithmic primitive of the Cauchy transform on an explicitly chosen slit. -/
def finiteCauchyPrimitive (F G : ℂ → ℂ) (ζ c z : ℂ) : ℂ :=
  G z + F ζ * Complex.log (c * (z - ζ))

theorem hasDerivAt_finiteCauchyPrimitive {F G : ℂ → ℂ} {ζ c z : ℂ}
    (hG : ∀ z, HasDerivAt G (dslope F ζ z) z) (hc : c ≠ 0)
    (hz : c * (z - ζ) ∈ Complex.slitPlane) :
    HasDerivAt (finiteCauchyPrimitive F G ζ c) (F z / (z - ζ)) z := by
  have hzn : z - ζ ≠ 0 := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero hz)).2
  have hlin : HasDerivAt (fun w : ℂ => c * (w - ζ)) c z := by
    convert ((hasDerivAt_id z).sub_const ζ).const_mul c using 1 <;> simp
  have hlog := (hlin.clog hz).const_mul (F ζ)
  have hh := (hG z).add hlog
  have he : dslope F ζ z + F ζ * (c / (c * (z - ζ))) = F z / (z - ζ) := by
    rw [dslope_of_ne F (sub_ne_zero.mp hzn), slope_def_field]
    field_simp
    ring
  rw [he] at hh
  exact hh

/-- Segment Cauchy transform computed by the selected logarithmic primitive. -/
theorem finiteContourSegmentIntegral_cauchy {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (ζ c a b : ℂ) (hG : ∀ z, HasDerivAt G (dslope F ζ z) z) (hc : c ≠ 0)
    (hslit : ∀ r ∈ Icc (0 : ℝ) 1, c * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane) :
    finiteContourSegmentIntegral (fun z => F z / (z - ζ)) a b =
      finiteCauchyPrimitive F G ζ c b - finiteCauchyPrimitive F G ζ c a := by
  apply finiteContourSegmentIntegral_eq_sub
  · intro r hr
    exact hasDerivAt_finiteCauchyPrimitive hG hc (hslit r hr)
  · apply (hF.continuous.comp (by unfold finiteContourSegment; fun_prop)).continuousOn.div
      (by unfold finiteContourSegment; fun_prop)
    intro r hr
    exact (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hslit r hr))).2

private theorem finiteContour_weighted_lt {A B C r : ℝ}
    (ha : A < C) (hb : B < C) (hr : r ∈ Icc (0 : ℝ) 1) : (1 - r) * A + r * B < C := by
  by_cases hz : r = 0
  · simpa only [hz, sub_zero, one_mul, zero_mul, add_zero] using ha
  · have hpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
    have h₁ := mul_lt_mul_of_pos_left hb hpos
    have h₂ := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hr.2)
    nlinarith

private theorem rotated_slit_segment_below {a b ζ : ℂ}
    (ha : a.im < ζ.im) (hb : b.im < ζ.im) :
    ∀ r ∈ Icc (0 : ℝ) 1, Complex.I * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane := by
  intro r hr
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    Complex.sub_im, zero_sub, finiteContourSegment_im]
  linarith [finiteContour_weighted_lt ha hb hr]

private theorem rotated_slit_segment_above {a b ζ : ℂ}
    (ha : ζ.im < a.im) (hb : ζ.im < b.im) :
    ∀ r ∈ Icc (0 : ℝ) 1, -Complex.I * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane := by
  intro r hr
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
    zero_mul, neg_mul, one_mul, Complex.sub_im, finiteContourSegment_im]
  linarith [finiteContour_weighted_lt (neg_lt_neg ha) (neg_lt_neg hb) hr]

private theorem rotated_slit_segment_right {a b ζ : ℂ} (ha : ζ.re < a.re) (hb : ζ.re < b.re)
    {c : ℂ} (hc : c = Complex.I ∨ c = -Complex.I) :
    ∀ r ∈ Icc (0 : ℝ) 1, c * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane := by
  intro r hr
  have hright : ζ.re < (finiteContourSegment a b r).re := by
    rw [finiteContourSegment_re]
    linarith [finiteContour_weighted_lt (neg_lt_neg ha) (neg_lt_neg hb) hr]
  apply Complex.mem_slitPlane_iff.mpr
  right
  rcases hc with rfl | rfl <;>
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, neg_mul, one_mul, zero_add, Complex.sub_re] <;> linarith

private theorem rotated_slit_segment_left {a b ζ : ℂ} (ha : a.re < ζ.re) (hb : b.re < ζ.re)
    {c : ℂ} (hc : c = Complex.I ∨ c = -Complex.I) :
    ∀ r ∈ Icc (0 : ℝ) 1, c * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane := by
  intro r hr
  have hleft : (finiteContourSegment a b r).re < ζ.re := by
    rw [finiteContourSegment_re]
    exact finiteContour_weighted_lt ha hb hr
  apply Complex.mem_slitPlane_iff.mpr
  right
  rcases hc with rfl | rfl <;>
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, neg_mul, one_mul, zero_add, Complex.sub_re] <;> linarith

/-- The four vertices of one capped contour graph, from left to right.
For `R ≥ √3`, the full positively oriented closed contour is the lower graph,
right vertical, reversed upper graph, and reversed left vertical: an octagon. -/
def finiteContourGraphVertex (sign R : ℝ) : ℕ → ℂ
  | 0 => (-R : ℝ) + ((sign * (R / Real.sqrt 3) : ℝ) : ℂ) * Complex.I
  | 1 => (-Real.sqrt 3 : ℝ) + (sign : ℂ) * Complex.I
  | 2 => (Real.sqrt 3 : ℂ) + (sign : ℂ) * Complex.I
  | _ => (R : ℂ) + ((sign * (R / Real.sqrt 3) : ℝ) : ℂ) * Complex.I

def finiteContourGraphIntegral (f : ℂ → ℂ) (sign R : ℝ) : ℂ :=
  ∑ k ∈ range 3, finiteContourSegmentIntegral f
    (finiteContourGraphVertex sign R k) (finiteContourGraphVertex sign R (k + 1))

/-- Actual positively oriented finite octagon used to cap the fixed contour. -/
def finiteCappedContourIntegral (f : ℂ → ℂ) (R : ℝ) : ℂ :=
  finiteContourGraphIntegral f (-1) R - finiteContourGraphIntegral f 1 R +
    finiteContourSegmentIntegral f (finiteContourGraphVertex (-1) R 3) (finiteContourGraphVertex 1 R 3) -
    finiteContourSegmentIntegral f (finiteContourGraphVertex (-1) R 0) (finiteContourGraphVertex 1 R 0)

private theorem finiteContourGraphIntegral_cauchy {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (ζ c : ℂ) (sign R : ℝ) (hG : ∀ z, HasDerivAt G (dslope F ζ z) z) (hc : c ≠ 0)
    (hslit : ∀ k < 3, ∀ r ∈ Icc (0 : ℝ) 1,
      c * (finiteContourSegment (finiteContourGraphVertex sign R k)
        (finiteContourGraphVertex sign R (k + 1)) r - ζ) ∈ Complex.slitPlane) :
    finiteContourGraphIntegral (fun z => F z / (z - ζ)) sign R =
      finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R 3) -
      finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R 0) := by
  unfold finiteContourGraphIntegral
  calc
    _ = ∑ k ∈ range 3,
        (finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R (k + 1)) -
          finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact finiteContourSegmentIntegral_cauchy hF ζ c _ _ hG hc (hslit k (Finset.mem_range.mp hk))
    _ = _ := Finset.sum_range_sub (fun k => finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R k)) 3

private theorem log_sub_log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log z - Complex.log (-z) = (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    ring

private theorem log_sub_log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log z - Complex.log (-z) = -(Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hz, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, neg_zero, add_zero]
    ring

/-- Cauchy's formula for the actual finite octagon, at every pole in its
central horizontal strip. In particular this covers every enclosed real node
and the crossing pole `iu` exactly when `|u|<1`. -/
theorem finiteCappedContourIntegral_cauchy_inside {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {R : ℝ} (hR : Real.sqrt 3 ≤ R) (ζ : ℂ) (hre : |ζ.re| < R) (him : |ζ.im| < 1) :
    finiteCappedContourIntegral (fun z => F z / (z - ζ)) R =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F ζ := by
  obtain ⟨G, hG⟩ := exists_entire_divided_difference_primitive hF ζ
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hH : 1 ≤ R / Real.sqrt 3 := (le_div_iff₀ hs).mpr (by simpa using hR)
  have hbelow (k : ℕ) (hk : k < 4) : (finiteContourGraphVertex (-1) R k).im < ζ.im := by
    interval_cases k <;> simp [finiteContourGraphVertex] <;> linarith [(abs_lt.mp him).1]
  have habove (k : ℕ) (hk : k < 4) : ζ.im < (finiteContourGraphVertex 1 R k).im := by
    interval_cases k <;> simp [finiteContourGraphVertex] <;> linarith [(abs_lt.mp him).2]
  have hLo := finiteContourGraphIntegral_cauchy hF ζ Complex.I (-1) R hG (by simp)
    (fun k hk => rotated_slit_segment_below (hbelow k (by omega)) (hbelow (k + 1) (by omega)))
  have hUp := finiteContourGraphIntegral_cauchy hF ζ (-Complex.I) 1 R hG (by simp)
    (fun k hk => rotated_slit_segment_above (habove k (by omega)) (habove (k + 1) (by omega)))
  have hright : ζ.re < (finiteContourGraphVertex (-1) R 3).re ∧
      ζ.re < (finiteContourGraphVertex 1 R 3).re := by
    constructor <;> simpa [finiteContourGraphVertex] using (abs_lt.mp hre).2
  have hleft : (finiteContourGraphVertex (-1) R 0).re < ζ.re ∧
      (finiteContourGraphVertex 1 R 0).re < ζ.re := by
    constructor <;> simpa [finiteContourGraphVertex] using (abs_lt.mp hre).1
  have hVr := finiteContourSegmentIntegral_cauchy hF ζ Complex.I _ _ hG (by simp)
    (rotated_slit_segment_right hright.1 hright.2 (Or.inl rfl))
  have hVl := finiteContourSegmentIntegral_cauchy hF ζ Complex.I _ _ hG (by simp)
    (rotated_slit_segment_left hleft.1 hleft.2 (Or.inl rfl))
  have hdiffR : finiteCauchyPrimitive F G ζ Complex.I (finiteContourGraphVertex 1 R 3) -
      finiteCauchyPrimitive F G ζ (-Complex.I) (finiteContourGraphVertex 1 R 3) =
      F ζ * ((Real.pi : ℂ) * Complex.I) := by
    have hh := log_sub_log_neg_of_im_pos (z := Complex.I * (finiteContourGraphVertex 1 R 3 - ζ))
      (by simpa [Complex.mul_im] using hright.2)
    rw [show -(Complex.I * (finiteContourGraphVertex 1 R 3 - ζ)) =
      -Complex.I * (finiteContourGraphVertex 1 R 3 - ζ) by ring] at hh
    unfold finiteCauchyPrimitive
    linear_combination F ζ * hh
  have hdiffL : finiteCauchyPrimitive F G ζ Complex.I (finiteContourGraphVertex 1 R 0) -
      finiteCauchyPrimitive F G ζ (-Complex.I) (finiteContourGraphVertex 1 R 0) =
      F ζ * (-(Real.pi : ℂ) * Complex.I) := by
    have hh := log_sub_log_neg_of_im_neg (z := Complex.I * (finiteContourGraphVertex 1 R 0 - ζ))
      (by simpa [Complex.mul_im] using hleft.2)
    rw [show -(Complex.I * (finiteContourGraphVertex 1 R 0 - ζ)) =
      -Complex.I * (finiteContourGraphVertex 1 R 0 - ζ) by ring] at hh
    unfold finiteCauchyPrimitive
    linear_combination F ζ * hh
  rw [finiteCappedContourIntegral, hLo, hUp, hVr, hVl]
  calc
    _ = (finiteCauchyPrimitive F G ζ Complex.I (finiteContourGraphVertex 1 R 3) -
          finiteCauchyPrimitive F G ζ (-Complex.I) (finiteContourGraphVertex 1 R 3)) -
        (finiteCauchyPrimitive F G ζ Complex.I (finiteContourGraphVertex 1 R 0) -
          finiteCauchyPrimitive F G ζ (-Complex.I) (finiteContourGraphVertex 1 R 0)) := by ring
    _ = _ := by rw [hdiffR, hdiffL]; push_cast; ring

private theorem finiteCappedContourIntegral_cauchy_zero_of_slit {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (ζ c : ℂ) (R : ℝ) (hc : c ≠ 0)
    (hgraphs : ∀ sign ∈ ({-1, 1} : Finset ℝ), ∀ k < 3, ∀ r ∈ Icc (0 : ℝ) 1,
      c * (finiteContourSegment (finiteContourGraphVertex sign R k)
        (finiteContourGraphVertex sign R (k + 1)) r - ζ) ∈ Complex.slitPlane)
    (hvertical : ∀ k ∈ ({0, 3} : Finset ℕ), ∀ r ∈ Icc (0 : ℝ) 1,
      c * (finiteContourSegment (finiteContourGraphVertex (-1) R k)
        (finiteContourGraphVertex 1 R k) r - ζ) ∈ Complex.slitPlane) :
    finiteCappedContourIntegral (fun z => F z / (z - ζ)) R = 0 := by
  obtain ⟨G, hG⟩ := exists_entire_divided_difference_primitive hF ζ
  have hlo := finiteContourGraphIntegral_cauchy hF ζ c (-1) R hG hc (hgraphs (-1) (by simp))
  have hup := finiteContourGraphIntegral_cauchy hF ζ c 1 R hG hc (hgraphs 1 (by simp))
  have hright := finiteContourSegmentIntegral_cauchy hF ζ c _ _ hG hc (hvertical 3 (by simp))
  have hleft := finiteContourSegmentIntegral_cauchy hF ζ c _ _ hG hc (hvertical 0 (by simp))
  rw [finiteCappedContourIntegral, hlo, hup, hright, hleft]
  ring

/-- A pole above the central strip has winding zero around the actual capped
octagon; the logarithm slit is the upward vertical ray from that pole. -/
theorem finiteCappedContourIntegral_cauchy_above {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {R u : ℝ} (hR : Real.sqrt 3 ≤ R) (hu : 1 < u) :
    finiteCappedContourIntegral (fun z => F z / (z - Complex.I * (u : ℂ))) R = 0 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hRp : 0 < R := hs.trans_le hR
  apply finiteCappedContourIntegral_cauchy_zero_of_slit hF _ Complex.I R (by simp)
  · intro sign hsign k hk
    interval_cases k
    · apply rotated_slit_segment_left (c := Complex.I) _ _ (Or.inl rfl)
      · simpa [finiteContourGraphVertex] using hRp
      · simp [finiteContourGraphVertex]
    · have hsign' : sign = -1 ∨ sign = 1 := by simpa using hsign
      apply rotated_slit_segment_below <;> rcases hsign' with rfl | rfl <;>
        simp [finiteContourGraphVertex] <;> linarith
    · apply rotated_slit_segment_right (c := Complex.I) _ _ (Or.inl rfl)
      · simp [finiteContourGraphVertex]
      · simpa [finiteContourGraphVertex] using hRp
  · intro k hk
    have hk' : k = 0 ∨ k = 3 := by simpa using hk
    rcases hk' with rfl | rfl
    · apply rotated_slit_segment_left (c := Complex.I) _ _ (Or.inl rfl) <;>
        simp [finiteContourGraphVertex] <;> linarith
    · apply rotated_slit_segment_right (c := Complex.I) _ _ (Or.inl rfl) <;>
        simp [finiteContourGraphVertex] <;> linarith

/-- The corresponding zero-winding identity for a pole below the strip. -/
theorem finiteCappedContourIntegral_cauchy_below {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {R u : ℝ} (hR : Real.sqrt 3 ≤ R) (hu : u < -1) :
    finiteCappedContourIntegral (fun z => F z / (z - Complex.I * (u : ℂ))) R = 0 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hRp : 0 < R := hs.trans_le hR
  apply finiteCappedContourIntegral_cauchy_zero_of_slit hF _ (-Complex.I) R (by simp)
  · intro sign hsign k hk
    interval_cases k
    · apply rotated_slit_segment_left (c := -Complex.I) _ _ (Or.inr rfl)
      · simpa [finiteContourGraphVertex] using hRp
      · simp [finiteContourGraphVertex]
    · have hsign' : sign = -1 ∨ sign = 1 := by simpa using hsign
      apply rotated_slit_segment_above <;> rcases hsign' with rfl | rfl <;>
        simp [finiteContourGraphVertex] <;> linarith
    · apply rotated_slit_segment_right (c := -Complex.I) _ _ (Or.inr rfl)
      · simp [finiteContourGraphVertex]
      · simpa [finiteContourGraphVertex] using hRp
  · intro k hk
    have hk' : k = 0 ∨ k = 3 := by simpa using hk
    rcases hk' with rfl | rfl
    · apply rotated_slit_segment_left (c := -Complex.I) _ _ (Or.inr rfl) <;>
        simp [finiteContourGraphVertex] <;> linarith
    · apply rotated_slit_segment_right (c := -Complex.I) _ _ (Or.inr rfl) <;>
        simp [finiteContourGraphVertex] <;> linarith

/-- Exact residue sign for the crossing pole in the source octagon. -/
theorem finiteCappedContourIntegral_crossing_pole {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {R : ℝ} (hR : Real.sqrt 3 ≤ R) (u : ℝ) (hu : |u| ≠ 1) :
    finiteCappedContourIntegral (fun z => F z / (Complex.I * (u : ℂ) - z)) R =
      if |u| < 1 then -((((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F (Complex.I * (u : ℂ))) else 0 := by
  have heq : (fun z => F z / (Complex.I * (u : ℂ) - z)) =
      fun z => -(F z / (z - Complex.I * (u : ℂ))) := by
    funext z
    rw [show Complex.I * (u : ℂ) - z = -(z - Complex.I * (u : ℂ)) by ring, div_neg]
  have hneg (f : ℂ → ℂ) : finiteCappedContourIntegral (fun z => -f z) R = -finiteCappedContourIntegral f R := by
    simp only [finiteCappedContourIntegral, finiteContourGraphIntegral, finiteContourSegmentIntegral,
      mul_neg, intervalIntegral.integral_neg, Finset.sum_neg_distrib]
    ring
  rw [heq, hneg]
  by_cases hinside : |u| < 1
  · rw [ite_eq_left hinside, finiteCappedContourIntegral_cauchy_inside hF hR]
    · simpa using (Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 3).trans_le hR
    · simpa using hinside
  · rw [ite_eq_right hinside]
    have hout : 1 < |u| := lt_of_le_of_ne (le_of_not_gt hinside) (Ne.symm hu)
    rcases (lt_abs.mp hout) with hpos | hneg'
    · rw [finiteCappedContourIntegral_cauchy_above hF hR hpos, neg_zero]
    · rw [finiteCappedContourIntegral_cauchy_below hF hR (by linarith : u < -1), neg_zero]

/-- The source closing segment at real coordinate `sign * R`. -/
def finiteContourClosingPoint (sign R v : ℝ) : ℂ := (sign * R : ℝ) + (v : ℂ) * Complex.I

/-- Exact source Gaussian exponent estimate on both vertical closing segments. -/
theorem finiteContourClosing_exponent_le {s R sign v : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (hsign : |sign| = 1) (hv : |v| ≤ R / Real.sqrt 3) (x : ℝ) :
    (v ^ 2 - (x - sign * R) ^ 2) / (2 * s) ≤ -R ^ 2 / (3 * s) + |x| * R / s := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hvsq : v ^ 2 ≤ R ^ 2 / 3 := by
    have hh := pow_le_pow_left₀ (abs_nonneg v) hv 2
    simpa only [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using hh
  have hsignsq : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hcross : x * sign * R ≤ |x| * R := by
    apply mul_le_mul_of_nonneg_right _ hR
    calc
      x * sign ≤ |x * sign| := le_abs_self _
      _ = |x| := by rw [abs_mul, hsign, mul_one]
  have he : -R ^ 2 / (3 * s) + |x| * R / s =
      (-(2 / 3 : ℝ) * R ^ 2 + 2 * |x| * R) / (2 * s) := by field_simp
  rw [he]
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * s)).mpr
  nlinarith [sq_nonneg x]

/-- Norm form of the exact closing-segment Gaussian estimate (source line 578). -/
theorem norm_heat_finiteContourClosing_le {s R sign v : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (hsign : |sign| = 1) (hv : |v| ≤ R / Real.sqrt 3) (x : ℝ) :
    ‖heat s (x : ℂ) (finiteContourClosingPoint sign R v)‖ ≤
      (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-R ^ 2 / (3 * s) + |x| * R / s) := by
  rw [norm_heat_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have he : -(((x : ℂ) - finiteContourClosingPoint sign R v) ^ 2).re / (2 * s) =
      (v ^ 2 - (x - sign * R) ^ 2) / (2 * s) := by
    simp only [finiteContourClosingPoint, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, zero_sub, sub_zero, add_zero]
    ring
  rw [he]
  exact finiteContourClosing_exponent_le hs hR hsign hv x

private theorem norm_cauchy_on_closing_le {R sign : ℝ} (hR : 0 < R) (hsign : |sign| = 1)
    (ζ : ℂ) (hζ : |ζ.re| ≤ R / 2) (v : ℝ) :
    ‖(finiteContourClosingPoint sign R v - ζ)⁻¹‖ ≤ 2 / R := by
  have hRabs : |sign * R| = R := by rw [abs_mul, hsign, one_mul, abs_of_pos hR]
  have hdiff : R - |ζ.re| ≤ |sign * R - ζ.re| := by
    simpa only [Real.norm_eq_abs, hRabs] using norm_sub_norm_le (sign * R) ζ.re
  have hnorm : R / 2 ≤ ‖finiteContourClosingPoint sign R v - ζ‖ := by
    apply le_trans (by linarith : R / 2 ≤ |sign * R - ζ.re|)
    simpa [finiteContourClosingPoint] using Complex.abs_re_le_norm (finiteContourClosingPoint sign R v - ζ)
  rw [norm_inv]
  have hh := inv_anti₀ (by positivity : 0 < R / 2) hnorm
  convert hh using 1
  field_simp

/-- The actual vertical closing edge for either sign. -/
def finiteContourVerticalIntegral (f : ℂ → ℂ) (sign R : ℝ) : ℂ :=
  finiteContourSegmentIntegral f (finiteContourClosingPoint sign R (-R / Real.sqrt 3))
    (finiteContourClosingPoint sign R (R / Real.sqrt 3))

/-- A closing edge has a uniform Gaussian-small Cauchy-transform bound. The
bound is independent of the imaginary part of the pole, which permits later
integration over the full real `u` variable. -/
theorem norm_finiteContourVerticalIntegral_cauchy_le {s R sign : ℝ}
    (hs : 0 < s) (hR : 0 < R) (hsign : |sign| = 1) (x : ℝ)
    (ζ : ℂ) (hζ : |ζ.re| ≤ R / 2) :
    ‖finiteContourVerticalIntegral (fun z => heat s (x : ℂ) z / (z - ζ)) sign R‖ ≤
      (4 / Real.sqrt 3) * (Real.sqrt (2 * Real.pi * s))⁻¹ *
        Real.exp (-R ^ 2 / (3 * s) + |x| * R / s) := by
  let H := R / Real.sqrt 3
  let a := finiteContourClosingPoint sign R (-H)
  let b := finiteContourClosingPoint sign R H
  have hH : 0 < H := div_pos hR (Real.sqrt_pos.mpr (by norm_num))
  have hseg (r : ℝ) : finiteContourSegment a b r = finiteContourClosingPoint sign R ((2 * r - 1) * H) := by
    apply Complex.ext
    · simp [a, b, finiteContourClosingPoint, finiteContourSegment]
    · simp [a, b, finiteContourClosingPoint, finiteContourSegment]
      ring
  have hdiff : b - a = ((2 * H : ℝ) : ℂ) * Complex.I := by
    simp only [a, b, finiteContourClosingPoint, Complex.ofReal_neg]
    push_cast
    ring
  have hnorm : ‖b - a‖ = 2 * H := by
    rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hbound : ∀ r ∈ uIoc (0 : ℝ) 1,
      ‖(b - a) * (heat s (x : ℂ) (finiteContourSegment a b r) /
        (finiteContourSegment a b r - ζ))‖ ≤
      (4 / Real.sqrt 3) * (Real.sqrt (2 * Real.pi * s))⁻¹ *
        Real.exp (-R ^ 2 / (3 * s) + |x| * R / s) := by
    intro r hr
    have hr' : 0 < r ∧ r ≤ 1 := by simpa only [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] using hr
    have hv : |(2 * r - 1) * H| ≤ R / Real.sqrt 3 := by
      change |(2 * r - 1) * H| ≤ H
      rw [abs_le]
      constructor <;> nlinarith
    rw [norm_mul, norm_div, div_eq_mul_inv, ← norm_inv, hnorm, hseg]
    have hh := norm_heat_finiteContourClosing_le hs hR.le hsign hv x
    have hi := norm_cauchy_on_closing_le hR hsign ζ hζ ((2 * r - 1) * H)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hh hi (by positivity) (by positivity)) (by positivity)).trans_eq
    dsimp only [H]
    field_simp
    ring
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [finiteContourVerticalIntegral, finiteContourSegmentIntegral, a, b, H,
    sub_zero, abs_one, mul_one, neg_div] using hh

/-- Exact change of real parameter on an oriented affine complex edge. -/
theorem finiteContourSegmentIntegral_affine (f : ℂ → ℂ) (c m : ℂ) (a b : ℝ) :
    finiteContourSegmentIntegral f (c + (a : ℂ) * m) (c + (b : ℂ) * m) =
      ∫ q in a..b, m * f (c + (q : ℂ) * m) := by
  by_cases hab : a = b
  · subst b
    simp [finiteContourSegmentIntegral, finiteContourSegment]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hpoint (r : ℝ) : finiteContourSegment (c + (a : ℂ) * m) (c + (b : ℂ) * m) r =
      c + ((a + (b - a) * r : ℝ) : ℂ) * m := by
    unfold finiteContourSegment
    push_cast
    ring
  have hdiff : (c + (b : ℂ) * m) - (c + (a : ℂ) * m) = ((b - a : ℝ) : ℂ) * m := by push_cast; ring
  unfold finiteContourSegmentIntegral
  simp_rw [hpoint, hdiff, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_add_mul (fun q : ℝ => m * f (c + (q : ℂ) * m)) hba a]
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, Complex.real_smul, Complex.ofReal_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hba), one_mul]

private def finiteContourLeftSlope (sign : ℝ) : ℂ := 1 - ((sign / Real.sqrt 3 : ℝ) : ℂ) * Complex.I
private def finiteContourRightSlope (sign : ℝ) : ℂ := 1 + ((sign / Real.sqrt 3 : ℝ) : ℂ) * Complex.I

private theorem contourPoint_left_affine (sign : ℝ) {q : ℝ} (hq : q ≤ -Real.sqrt 3) :
    contourPoint sign q = (q : ℂ) * finiteContourLeftSlope sign := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hqneg : q ≤ 0 := by linarith
  have hh : 1 ≤ |q| / Real.sqrt 3 := (le_div_iff₀ hs).mpr (by rw [abs_of_nonpos hqneg]; linarith)
  unfold contourPoint contourHeight finiteContourLeftSlope
  rw [max_eq_right hh, abs_of_nonpos hqneg]
  push_cast
  ring

private theorem contourPoint_right_affine (sign : ℝ) {q : ℝ} (hq : Real.sqrt 3 ≤ q) :
    contourPoint sign q = (q : ℂ) * finiteContourRightSlope sign := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hqpos : 0 ≤ q := hs.le.trans hq
  have hh : 1 ≤ |q| / Real.sqrt 3 := (le_div_iff₀ hs).mpr (by simpa only [abs_of_nonneg hqpos, one_mul] using hq)
  unfold contourPoint contourHeight finiteContourRightSlope
  rw [max_eq_right hh, abs_of_nonneg hqpos]
  push_cast
  ring

private theorem contourTangent_left (sign : ℝ) {q : ℝ} (hq : q < -Real.sqrt 3) :
    contourTangent sign q = finiteContourLeftSlope sign := by
  simp only [contourTangent, contourSlope, ite_eq_left hq, finiteContourLeftSlope]
  push_cast
  ring

private theorem contourTangent_right (sign : ℝ) {q : ℝ} (hq : Real.sqrt 3 < q) :
    contourTangent sign q = finiteContourRightSlope sign := by
  have hnot : ¬ q < -Real.sqrt 3 := by have hh := Real.sqrt_nonneg (3 : ℝ); linarith
  simp only [contourTangent, contourSlope, ite_eq_right hnot, ite_eq_left hq, finiteContourRightSlope]
  push_cast
  ring

private theorem contourTangent_middle (sign : ℝ) {q : ℝ} (hq : |q| ≤ Real.sqrt 3) :
    contourTangent sign q = 1 := by
  have hh := abs_le.mp hq
  simp only [contourTangent, contourSlope, ite_eq_right (not_lt.mpr hh.1),
    ite_eq_right (not_lt.mpr hh.2), mul_zero, Complex.ofReal_zero, zero_mul, add_zero]

/-- Exact identification of the six sloped/horizontal graph edges with the
truncated fixed `q` parameter, including the harmless corner tangent values. -/
theorem finiteContourGraphIntegral_eq_interval (f : ℂ → ℂ) (sign : ℝ) {R : ℝ}
    (hR : Real.sqrt 3 ≤ R)
    (hf : Integrable (fun q : ℝ => f (contourPoint sign q) * contourTangent sign q)) :
    finiteContourGraphIntegral f sign R =
      ∫ q in (-R)..R, f (contourPoint sign q) * contourTangent sign q := by
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have he0 : finiteContourGraphVertex sign R 0 = 0 + ((-R : ℝ) : ℂ) * finiteContourLeftSlope sign := by
    simp [finiteContourGraphVertex, finiteContourLeftSlope]
    ring
  have he1 : finiteContourGraphVertex sign R 1 = 0 + ((-Real.sqrt 3 : ℝ) : ℂ) * finiteContourLeftSlope sign := by
    simp [finiteContourGraphVertex, finiteContourLeftSlope]
    field_simp
    ring
  have he2 : finiteContourGraphVertex sign R 2 = 0 + (Real.sqrt 3 : ℂ) * finiteContourRightSlope sign := by
    simp [finiteContourGraphVertex, finiteContourRightSlope]
    field_simp
  have he3 : finiteContourGraphVertex sign R 3 = 0 + (R : ℂ) * finiteContourRightSlope sign := by
    simp [finiteContourGraphVertex, finiteContourRightSlope]
    ring
  have h0 : finiteContourSegmentIntegral f (finiteContourGraphVertex sign R 0) (finiteContourGraphVertex sign R 1) =
      ∫ q in (-R)..(-Real.sqrt 3), f (contourPoint sign q) * contourTangent sign q := by
    rw [he0, he1, finiteContourSegmentIntegral_affine]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (-Real.sqrt 3)] with q hq hr
    have hr' : q ∈ Ioc (-R) (-Real.sqrt 3) := by
      simpa only [Set.uIoc_of_le (by linarith : -R ≤ -Real.sqrt 3)] using hr
    have hqr : q ≤ -Real.sqrt 3 := hr'.2
    have hqlt : q < -Real.sqrt 3 := lt_of_le_of_ne hqr hq
    rw [contourPoint_left_affine sign hqr, contourTangent_left sign hqlt, zero_add, mul_comm]
  have h1 : finiteContourSegmentIntegral f (finiteContourGraphVertex sign R 1) (finiteContourGraphVertex sign R 2) =
      ∫ q in (-Real.sqrt 3)..(Real.sqrt 3), f (contourPoint sign q) * contourTangent sign q := by
    have hv1 : finiteContourGraphVertex sign R 1 = (sign : ℂ) * Complex.I + ((-Real.sqrt 3 : ℝ) : ℂ) * 1 := by simp [finiteContourGraphVertex]; ring
    have hv2 : finiteContourGraphVertex sign R 2 = (sign : ℂ) * Complex.I + (Real.sqrt 3 : ℂ) * 1 := by simp [finiteContourGraphVertex]; ring
    rw [hv1, hv2, finiteContourSegmentIntegral_affine]
    apply intervalIntegral.integral_congr
    intro q hq
    dsimp only
    have hh : |q| ≤ Real.sqrt 3 := by
      rw [abs_le]
      have hh' : -Real.sqrt 3 ≤ q ∧ q ≤ Real.sqrt 3 := by simpa only [Set.uIcc_of_le (by have hh := Real.sqrt_nonneg (3 : ℝ); linarith : -Real.sqrt 3 ≤ Real.sqrt 3), Set.mem_Icc] using hq
      exact hh'
    rw [contourPoint_eq_horizontal hh, contourTangent_middle sign hh]
    simp [add_comm]
  have h2 : finiteContourSegmentIntegral f (finiteContourGraphVertex sign R 2) (finiteContourGraphVertex sign R 3) =
      ∫ q in (Real.sqrt 3)..R, f (contourPoint sign q) * contourTangent sign q := by
    rw [he2, he3, finiteContourSegmentIntegral_affine]
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall (fun q hr => by
      have hr' : q ∈ Ioc (Real.sqrt 3) R := by simpa only [Set.uIoc_of_le hR] using hr
      rw [contourPoint_right_affine sign hr'.1.le, contourTangent_right sign hr'.1, zero_add, mul_comm])

  simp only [finiteContourGraphIntegral, sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd]
  rw [h0, h1, h2,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable) (hf.intervalIntegrable),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable) (hf.intervalIntegrable)]

/-- An elementary Gaussian majorant for the heat factor on the whole fixed
contour, including its horizontal middle. -/
theorem norm_heat_contour_le_gaussian {s sign : ℝ} (hs : 0 < s) (hsign : |sign| = 1)
    (x q : ℝ) :
    ‖heat s (x : ℂ) (contourPoint sign q)‖ ≤
      ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp ((1 + 3 * x ^ 2) / (2 * s))) *
        Real.exp (-(1 / (6 * s)) * q ^ 2) := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hh : contourHeight q ^ 2 ≤ 1 + q ^ 2 / 3 := by
    unfold contourHeight
    by_cases hq : 1 ≤ |q| / Real.sqrt 3
    · rw [max_eq_right hq, div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    · rw [max_eq_left (le_of_not_ge hq)]
      nlinarith [sq_nonneg q]
  have hsignsq : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hzsq : ((contourPoint sign q) ^ 2).re = q ^ 2 - contourHeight q ^ 2 := by
    calc
      _ = q ^ 2 - sign ^ 2 * contourHeight q ^ 2 := by
        simp only [pow_two, Complex.mul_re, contourPoint_re, contourPoint_im]
        ring
      _ = _ := by rw [hsignsq, one_mul]
  rw [norm_heat_outer_eq, contourPoint_re, hzsq]
  have he : -(x ^ 2 - 2 * x * q + (q ^ 2 - contourHeight q ^ 2)) / (2 * s) ≤
      (1 + 3 * x ^ 2) / (2 * s) - q ^ 2 / (6 * s) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * s)).mpr
    have hr : ((1 + 3 * x ^ 2) / (2 * s) - q ^ 2 / (6 * s)) * (2 * s) =
        1 + 3 * x ^ 2 - q ^ 2 / 3 := by field_simp; ring
    rw [hr]
    nlinarith [sq_nonneg (q - 3 * x)]
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * s))⁻¹ *
        Real.exp ((1 + 3 * x ^ 2) / (2 * s) - q ^ 2 / (6 * s)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add, show -(q ^ 2 / (6 * s)) = -(1 / (6 * s)) * q ^ 2 by ring]
      ring

/-- Integrability of a contour heat Cauchy transform follows from any uniform
bound for its inverse denominator. This input is discharged below for all
real poles and for all imaginary poles away from the two crossings. -/
theorem integrable_heat_cauchy_contour_of_bound {s sign : ℝ} (hs : 0 < s)
    (hsign : |sign| = 1) (x : ℝ) (ζ : ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ q, ‖(contourPoint sign q - ζ)⁻¹‖ ≤ K) :
    Integrable (fun q : ℝ => heat s (x : ℂ) (contourPoint sign q) /
      (contourPoint sign q - ζ) * contourTangent sign q) := by
  let C := (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp ((1 + 3 * x ^ 2) / (2 * s))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hm : AEStronglyMeasurable (fun q : ℝ => heat s (x : ℂ) (contourPoint sign q) /
      (contourPoint sign q - ζ) * contourTangent sign q) := by
    apply Measurable.aestronglyMeasurable
    unfold heat
    fun_prop
  apply ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (6 * s))).const_mul (2 * C * K)).mono' hm
  exact Eventually.of_forall (fun q => by
    rw [norm_mul, norm_div, div_eq_mul_inv, ← norm_inv]
    have hh := norm_heat_contour_le_gaussian hs hsign x q
    have ht := norm_contourTangent_le_two sign q hsign
    apply (mul_le_mul (mul_le_mul hh (hbound q) (by positivity) (by positivity)) ht (by positivity) (by positivity)).trans_eq
    dsimp only [C]
    ring)

/-- Real nodes have inverse distance at most one from either contour graph. -/
theorem integrable_heat_cauchy_contour_real {s sign : ℝ} (hs : 0 < s)
    (hsign : |sign| = 1) (x a : ℝ) :
    Integrable (fun q : ℝ => heat s (x : ℂ) (contourPoint sign q) /
      (contourPoint sign q - (a : ℂ)) * contourTangent sign q) := by
  apply integrable_heat_cauchy_contour_of_bound hs hsign x (a : ℂ) (K := 1) zero_le_one
  intro q
  have hh : 1 ≤ |(contourPoint sign q - (a : ℂ)).im| := by
    simp only [Complex.sub_im, contourPoint_im, Complex.ofReal_im, sub_zero, abs_mul, hsign, one_mul]
    unfold contourHeight
    rw [abs_of_nonneg (le_max_of_le_left zero_le_one)]
    exact le_max_left _ _
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (hh.trans (Complex.abs_im_le_norm _))

/-- Imaginary poles away from `±i` give absolutely integrable one-dimensional
contour transforms; the crossings themselves will be handled jointly. -/
theorem integrable_heat_cauchy_contour_imag {s sign : ℝ} (hs : 0 < s)
    (hsign : |sign| = 1) (x u : ℝ) (hu : |u| ≠ 1) :
    Integrable (fun q : ℝ => heat s (x : ℂ) (contourPoint sign q) /
      (contourPoint sign q - Complex.I * (u : ℂ)) * contourTangent sign q) := by
  have hdiff : sign - u ≠ 0 := by
    intro hh
    have he : sign = u := sub_eq_zero.mp hh
    exact hu (he ▸ hsign)
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  apply integrable_heat_cauchy_contour_of_bound hs hsign x _
    (K := max (Real.sqrt 3)⁻¹ |sign - u|⁻¹) (le_max_of_le_left (inv_nonneg.mpr hsqrt.le))
  intro q
  rw [norm_inv]
  by_cases hq : |q| ≤ Real.sqrt 3
  · have hh : |sign - u| ≤ ‖contourPoint sign q - Complex.I * (u : ℂ)‖ := by
      simpa only [contourPoint_eq_horizontal hq, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] using
        Complex.abs_im_le_norm (contourPoint sign q - Complex.I * (u : ℂ))
    exact (inv_anti₀ (abs_pos.mpr hdiff) hh).trans (le_max_right _ _)
  · have hh : Real.sqrt 3 ≤ ‖contourPoint sign q - Complex.I * (u : ℂ)‖ := by
      apply (le_of_not_ge hq).trans
      simpa using Complex.abs_re_le_norm (contourPoint sign q - Complex.I * (u : ℂ))
    exact (inv_anti₀ hsqrt hh).trans (le_max_left _ _)

/-- Centered interval truncations of an absolutely integrable real-line
function converge to its actual Lebesgue integral. -/
theorem tendsto_centered_intervalIntegral {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ q in (-R)..R, g q) atTop (𝓝 (∫ q, g q)) := by
  have hh : Tendsto (fun R : ℝ => ∫ q, (Ioc (-R) R).indicator g q) atTop (𝓝 (∫ q, g q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun q => ‖g q‖)
    · exact Eventually.of_forall (fun R => hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    · exact Eventually.of_forall (fun R => Eventually.of_forall (fun q => by
        by_cases hq : q ∈ Ioc (-R) R <;> simp [hq]))
    · exact hg.norm
    · exact Eventually.of_forall (fun q => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop (|q| + 1)] with R hR
        have hq : q ∈ Ioc (-R) R := by constructor <;> linarith [le_abs_self q, neg_abs_le q]
        rw [indicator_of_mem hq])
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith : -R ≤ R)]

/-- The actual truncated fixed contour graphs tend to the corresponding
real-line contour parameter integral. -/
theorem tendsto_finiteContourGraphIntegral {f : ℂ → ℂ} (sign : ℝ)
    (hf : Integrable (fun q : ℝ => f (contourPoint sign q) * contourTangent sign q)) :
    Tendsto (fun R => finiteContourGraphIntegral f sign R) atTop
      (𝓝 (∫ q : ℝ, f (contourPoint sign q) * contourTangent sign q)) := by
  apply (tendsto_centered_intervalIntegral hf).congr'
  filter_upwards [eventually_ge_atTop (Real.sqrt 3)] with R hR
  exact (finiteContourGraphIntegral_eq_interval f sign hR hf).symm

/-- Gaussian closing edges vanish at infinity, with no bound on the imaginary
part of the fixed pole. -/
theorem tendsto_finiteContourVerticalIntegral_cauchy {s sign : ℝ}
    (hs : 0 < s) (hsign : |sign| = 1) (x : ℝ) (ζ : ℂ) :
    Tendsto (fun R => finiteContourVerticalIntegral (fun z => heat s (x : ℂ) z / (z - ζ)) sign R)
      atTop (𝓝 0) := by
  let C := (4 / Real.sqrt 3) * (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (3 * x ^ 2 / (2 * s))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hpoly : Tendsto (fun R : ℝ => R ^ 2 / (6 * s)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).atTop_div_const (by positivity)
  have hgauss : Tendsto (fun R : ℝ => C * Real.exp (-R ^ 2 / (6 * s))) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpoly).const_mul C
    simpa only [Function.comp_def, neg_div, mul_zero] using hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hgauss
  filter_upwards [eventually_gt_atTop (max 0 (2 * |ζ.re|))] with R hR
  have hRp : 0 < R := (le_max_left _ _).trans_lt hR
  have hζ : |ζ.re| ≤ R / 2 := by linarith [le_max_right 0 (2 * |ζ.re|)]
  apply (norm_finiteContourVerticalIntegral_cauchy_le hs hRp hsign x ζ hζ).trans
  have he : -R ^ 2 / (3 * s) + |x| * R / s ≤ -R ^ 2 / (6 * s) + 3 * x ^ 2 / (2 * s) := by
    apply (le_of_mul_le_mul_right _ (by positivity : 0 < 6 * s))
    have hleft : (-R ^ 2 / (3 * s) + |x| * R / s) * (6 * s) = -2 * R ^ 2 + 6 * |x| * R := by field_simp; ring
    have hright : (-R ^ 2 / (6 * s) + 3 * x ^ 2 / (2 * s)) * (6 * s) = -R ^ 2 + 9 * x ^ 2 := by field_simp; ring
    rw [hleft, hright]
    nlinarith [sq_nonneg (R - 3 * |x|), sq_abs x]
  calc
    _ ≤ (4 / Real.sqrt 3) * (Real.sqrt (2 * Real.pi * s))⁻¹ *
        Real.exp (-R ^ 2 / (6 * s) + 3 * x ^ 2 / (2 * s)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by dsimp only [C]; rw [Real.exp_add]; ring

private theorem finiteCappedContourIntegral_eq_graphs_vertical (f : ℂ → ℂ) (R : ℝ) :
    finiteCappedContourIntegral f R = finiteContourGraphIntegral f (-1) R - finiteContourGraphIntegral f 1 R +
      finiteContourVerticalIntegral f 1 R - finiteContourVerticalIntegral f (-1) R := by
  simp only [finiteCappedContourIntegral, finiteContourVerticalIntegral, finiteContourGraphVertex,
    finiteContourClosingPoint, neg_one_mul, one_mul, neg_div]

private theorem tendsto_finiteCappedContourIntegral_heat_cauchy {s : ℝ} (hs : 0 < s)
    (x : ℝ) (ζ : ℂ)
    (hm : Integrable (fun q : ℝ => heat s (x : ℂ) (contourPoint (-1) q) /
      (contourPoint (-1) q - ζ) * contourTangent (-1) q))
    (hp : Integrable (fun q : ℝ => heat s (x : ℂ) (contourPoint 1 q) /
      (contourPoint 1 q - ζ) * contourTangent 1 q)) :
    Tendsto (fun R => finiteCappedContourIntegral (fun z => heat s (x : ℂ) z / (z - ζ)) R) atTop
      (𝓝 ((∫ q : ℝ, heat s (x : ℂ) (contourPoint (-1) q) /
        (contourPoint (-1) q - ζ) * contourTangent (-1) q) -
      ∫ q : ℝ, heat s (x : ℂ) (contourPoint 1 q) /
        (contourPoint 1 q - ζ) * contourTangent 1 q)) := by
  simp only [finiteCappedContourIntegral_eq_graphs_vertical]
  simpa only [add_zero, sub_zero] using
    (((tendsto_finiteContourGraphIntegral (-1) hm).sub (tendsto_finiteContourGraphIntegral 1 hp)).add
      (tendsto_finiteContourVerticalIntegral_cauchy hs (by norm_num : |(1 : ℝ)| = 1) x ζ)).sub
      (tendsto_finiteContourVerticalIntegral_cauchy hs (by norm_num : |(-1 : ℝ)| = 1) x ζ)

/-- Real-node Cauchy formula for the full unbounded fixed contour, obtained by
closing the actual octagons and sending their vertical edges to infinity. -/
theorem fixedContour_heat_cauchy_real {s : ℝ} (hs : 0 < s) (x a : ℝ) :
    (∫ q : ℝ, heat s (x : ℂ) (contourPoint (-1) q) /
      (contourPoint (-1) q - (a : ℂ)) * contourTangent (-1) q) -
    (∫ q : ℝ, heat s (x : ℂ) (contourPoint 1 q) /
      (contourPoint 1 q - (a : ℂ)) * contourTangent 1 q) =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * heat s (x : ℂ) (a : ℂ) := by
  have hF : Differentiable ℂ (fun z => heat s (x : ℂ) z) := by unfold heat; fun_prop
  have hlim := tendsto_finiteCappedContourIntegral_heat_cauchy hs x (a : ℂ)
    (integrable_heat_cauchy_contour_real hs (by norm_num) x a)
    (integrable_heat_cauchy_contour_real hs (by norm_num) x a)
  have hc : Tendsto (fun R => finiteCappedContourIntegral (fun z => heat s (x : ℂ) z / (z - (a : ℂ))) R)
      atTop (𝓝 ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) * heat s (x : ℂ) (a : ℂ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Real.sqrt 3), eventually_gt_atTop |a|] with R hR ha
    exact (finiteCappedContourIntegral_cauchy_inside hF hR (a : ℂ) (by simpa using ha) (by simp)).symm
  exact tendsto_nhds_unique hlim hc

/-- Imaginary-pole Cauchy formula on the full unbounded fixed contour.
Its negative in the source integrand produces exactly the residue correction. -/
theorem fixedContour_heat_cauchy_imag {s : ℝ} (hs : 0 < s) (x u : ℝ) (hu : |u| ≠ 1) :
    (∫ q : ℝ, heat s (x : ℂ) (contourPoint (-1) q) /
      (contourPoint (-1) q - Complex.I * (u : ℂ)) * contourTangent (-1) q) -
    (∫ q : ℝ, heat s (x : ℂ) (contourPoint 1 q) /
      (contourPoint 1 q - Complex.I * (u : ℂ)) * contourTangent 1 q) =
      if |u| < 1 then (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * heat s (x : ℂ) (Complex.I * (u : ℂ)) else 0 := by
  have hF : Differentiable ℂ (fun z => heat s (x : ℂ) z) := by unfold heat; fun_prop
  have hlim := tendsto_finiteCappedContourIntegral_heat_cauchy hs x (Complex.I * (u : ℂ))
    (integrable_heat_cauchy_contour_imag hs (by norm_num) x u hu)
    (integrable_heat_cauchy_contour_imag hs (by norm_num) x u hu)
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Real.sqrt 3)] with R hR
  by_cases hinside : |u| < 1
  · rw [ite_eq_left hinside]
    exact (finiteCappedContourIntegral_cauchy_inside hF hR _
      (by simpa using (Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 3).trans_le hR)
      (by simpa using hinside)).symm
  · rw [ite_eq_right hinside]
    have hout : 1 < |u| := lt_of_le_of_ne (le_of_not_gt hinside) (Ne.symm hu)
    rcases lt_abs.mp hout with hpos | hneg
    · exact (finiteCappedContourIntegral_cauchy_above hF hR hpos).symm
    · exact (finiteCappedContourIntegral_cauchy_below hF hR (by linarith)).symm

private def finiteContourZeroTail : ReciprocalTail 1 where
  value _ := 0
  nonneg _ := le_rfl
  ordered _ _ _ := le_rfl
  belowCutoff := by norm_num
  squareSummable := by simp

private def finiteContourZeroInner : InnerRoots 1 where
  value _ := 0
  nonneg _ := le_rfl
  ordered _ _ _ := le_rfl
  belowCutoff := by norm_num
  finitelyMany := by simp
  zeroCount := 0

private def finiteContourZeroData : ExtendedInitial 1 where
  posTail := finiteContourZeroTail
  negTail := finiteContourZeroTail
  posInner := finiteContourZeroInner
  negInner := finiteContourZeroInner
  zeroConvention := rfl
  gamma1 := 0
  delta := 0
  squareBound := by simp [finiteContourZeroTail]

private theorem finiteContourZeroData_gamma2 : finiteContourZeroData.gamma2 = 0 := by
  simp [ExtendedInitial.gamma2, ExtendedInitial.tailSquares, finiteContourZeroData, finiteContourZeroTail]

private theorem finiteContourZeroData_canonical (z : ℂ) : finiteContourZeroData.canonical z = 1 := by
  unfold ExtendedInitial.canonical
  rw [finiteContourZeroData_gamma2]
  simp [finiteContourZeroData, finiteContourZeroInner, finiteContourZeroTail, InnerRoots.indices, genusFactor]

/-- The bare heat/Cauchy joint integrand is absolutely integrable across the
two crossings. This specializes the checked Gaussian/crossing envelope to the
zero-root canonical datum, whose canonical function is exactly one. -/
theorem integrable_heat_cauchy_joint {s t sign : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsign : |sign| = 1) (x y : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      heat s (x : ℂ) (contourPoint sign p.1) * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) *
      (Complex.I * (p.2 : ℂ) - contourPoint sign p.1)⁻¹ * contourTangent sign p.1) := by
  let a := min s t / 2
  let T := max s t + 1
  let L := max |x| |y|
  have ha : 0 < a := half_pos (lt_min hs ht)
  have hsT : s ≤ T := by dsimp only [T]; linarith [le_max_left s t]
  have htT : t ≤ T := by dsimp only [T]; linarith [le_max_right s t]
  have has : a ≤ s := by dsimp only [a]; linarith [min_le_left s t, lt_min hs ht]
  have hat : a ≤ t := by dsimp only [a]; linarith [min_le_right s t, lt_min hs ht]
  have haT : a < T := by dsimp only [a, T]; linarith [min_le_left s t, le_max_left s t, lt_min hs ht]
  have hL : 0 ≤ L := (abs_nonneg x).trans (le_max_left _ _)
  have hT : T ∈ finiteContourZeroData.times := by
    change 0 < T ∧ finiteContourZeroData.gamma2 * T < 1
    rw [finiteContourZeroData_gamma2]
    exact ⟨hs.trans_le hsT, by norm_num⟩
  have hconv : ExtendedInitial.Converges (fun _ : ℕ => finiteContourZeroData) finiteContourZeroData :=
    ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
      fun _ => tendsto_const_nhds, Eventually.of_forall (fun _ => ⟨rfl, rfl⟩), tendsto_const_nhds, tendsto_const_nhds⟩
  obtain ⟨c, hc, C, hC, N, hu, hv⟩ := contourIntegrand_gaussian_bounds (by norm_num : 0 < (1 : ℝ)) hconv ha haT hT hL
  have hbox : ((s, x), (t, y)) ∈ contourParameterBox a T L := by
    exact ⟨⟨⟨has, hsT⟩, abs_le.mp (le_max_left _ _)⟩, ⟨⟨hat, htT⟩, abs_le.mp (le_max_right _ _)⟩⟩
  have hi : Integrable (fun p : ℝ × ℝ => contourIntegrand finiteContourZeroData s x t y sign p.1 p.2) :=
    (integrable_contourGlobalEnvelope hc C sign).mono'
      (measurable_contourIntegrand finiteContourZeroData s x t y sign).aestronglyMeasurable
      (Eventually.of_forall (fun p => contourGaussianBound_le_globalEnvelope hc hC.le hv hsign p hbox))
  simpa only [contourIntegrand, analyticContourCore, finiteContourZeroData_canonical, div_one, mul_one] using hi

/-- Gaussian moments give absolute integrability of every imaginary monomial
against the exact complex inner heat factor. -/
theorem integrable_heat_inner_mul_imag_pow {t : ℝ} (ht : 0 < t) (y : ℝ) (n : ℕ) :
    Integrable (fun u : ℝ => heat t (-Complex.I * (y : ℂ)) (u : ℂ) * (Complex.I * (u : ℂ)) ^ n) := by
  let C := (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (y ^ 2 / (2 * t))
  have hbase : Integrable (fun u : ℝ => |u| ^ n * Real.exp (-(1 / (2 * t)) * u ^ 2)) := by
    have hh := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * t)) (by positivity)
      (s := (n : ℝ)) (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)).norm
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)] using hh
  apply (hbase.const_mul C).mono'
  · apply Measurable.aestronglyMeasurable
    unfold heat
    fun_prop
  · exact Eventually.of_forall (fun u => by
      rw [norm_mul, norm_pow, norm_heat_inner_eq, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      apply le_of_eq
      have he : (y ^ 2 - u ^ 2) / (2 * t) = y ^ 2 / (2 * t) + (-(1 / (2 * t)) * u ^ 2) := by ring
      rw [he, Real.exp_add]
      dsimp only [C]
      ring)

/-- Every finite polynomial is absolutely integrable against the source inner
heat factor. No contour or residue premise occurs in this estimate. -/
theorem integrable_heat_inner_mul_polynomial {t : ℝ} (ht : 0 < t) (y : ℝ) (P : ℂ[X]) :
    Integrable (fun u : ℝ => heat t (-Complex.I * (y : ℂ)) (u : ℂ) * P.eval (Complex.I * (u : ℂ))) := by
  rw [← P.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  apply integrable_finsetSum
  intro n hn
  have hh := (integrable_heat_inner_mul_imag_pow ht y n).mul_const (P.coeff n)
  convert hh using 1
  funext u
  ring

/-- The finite source weight is exactly evaluation of the checked polynomial
Lagrange basis, for arbitrary finite labels. -/
theorem finiteLagrangeWeight_eq_eval_basis {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι → ℂ) (i : ι) (w : ℂ) :
    finiteLagrangeWeight S a i w = (Lagrange.basis S a i).eval w := by
  unfold finiteLagrangeWeight Lagrange.basis
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

theorem integrable_heat_inner_mul_finiteLagrange {ι : Type*} [DecidableEq ι]
    {t : ℝ} (ht : 0 < t) (y : ℝ) (S : Finset ι) (a : ι → ℂ) (i : ι) :
    Integrable (fun u : ℝ => heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
      finiteLagrangeWeight S a i (Complex.I * (u : ℂ))) := by
  simpa only [finiteLagrangeWeight_eq_eval_basis] using
    integrable_heat_inner_mul_polynomial ht y (Lagrange.basis S a i)

/-- The finite product integrand, with arbitrary finite distinct real labels. -/
def finiteSimpleContourIntegrand {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (s x t y sign : ℝ) (p : ℝ × ℝ) : ℂ :=
  let z := contourPoint sign p.1
  let w := Complex.I * (p.2 : ℂ)
  heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) *
    (w - z)⁻¹ * (∏ i, (w - (a i : ℂ)) / (z - (a i : ℂ))) * contourTangent sign p.1

def finiteContourLagrangeJointTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (i : ι) (s x t y sign : ℝ) (p : ℝ × ℝ) : ℂ :=
  heat s (x : ℂ) (contourPoint sign p.1) * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) *
    (finiteLagrangeWeight univ (fun j => (a j : ℂ)) i (Complex.I * (p.2 : ℂ)) /
      (contourPoint sign p.1 - (a i : ℂ))) * contourTangent sign p.1

def finiteContourCrossingJointTerm (s x t y sign : ℝ) (p : ℝ × ℝ) : ℂ :=
  heat s (x : ℂ) (contourPoint sign p.1) * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) *
    (Complex.I * (p.2 : ℂ) - contourPoint sign p.1)⁻¹ * contourTangent sign p.1

private theorem contourPoint_ne_real_of_sign {sign : ℝ} (hsign : |sign| = 1) (q a : ℝ) :
    contourPoint sign q ≠ (a : ℂ) := by
  intro he
  have hh : sign * contourHeight q = 0 := by simpa using congrArg Complex.im he
  have hs : sign ≠ 0 := by intro hz; simp [hz] at hsign
  have hH : contourHeight q ≠ 0 := ne_of_gt (by unfold contourHeight; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact (mul_ne_zero hs hH) hh

private theorem contourPoint_ne_imag_of_sign {sign : ℝ} (hsign : |sign| = 1) (q u : ℝ)
    (hu : |u| ≠ 1) : contourPoint sign q ≠ Complex.I * (u : ℂ) := by
  intro he
  have hq : q = 0 := by simpa using congrArg Complex.re he
  subst q
  have hh : sign = u := by simpa [contourPoint, contourHeight] using congrArg Complex.im he
  exact hu (hh ▸ hsign)

/-- Exact partial fractions at every nonsingular contour point. -/
theorem finiteSimpleContourIntegrand_partial_fractions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) (s x t y sign : ℝ) (hsign : |sign| = 1)
    (p : ℝ × ℝ) (hu : |p.2| ≠ 1) :
    finiteSimpleContourIntegrand a s x t y sign p =
      (∑ i, finiteContourLagrangeJointTerm a i s x t y sign p) + finiteContourCrossingJointTerm s x t y sign p := by
  let z := contourPoint sign p.1
  let w := Complex.I * (p.2 : ℂ)
  have hpf := finite_cauchy_partial_fractions (fun i => (a i : ℂ))
    (fun i j hij => ha (Complex.ofReal_injective hij)) z w
    (fun i => contourPoint_ne_real_of_sign hsign p.1 (a i)) (contourPoint_ne_imag_of_sign hsign p.1 p.2 hu)
  have heinv : -(z - w)⁻¹ = (w - z)⁻¹ := by rw [show z - w = -(w - z) by ring, inv_neg, neg_neg]
  have hpf' : (w - z)⁻¹ * (∏ i, (w - (a i : ℂ)) / (z - (a i : ℂ))) =
      (∑ i, finiteLagrangeWeight univ (fun i => (a i : ℂ)) i w / (z - (a i : ℂ))) + (w - z)⁻¹ := by
    calc
      _ = _ := hpf
      _ = _ := by rw [← heinv]; ring
  have hh := congrArg (fun r : ℂ => heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) * r * contourTangent sign p.1) hpf'
  simpa only [finiteSimpleContourIntegrand, finiteContourLagrangeJointTerm, finiteContourCrossingJointTerm,
    z, w, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc] using hh

private theorem ae_second_ne_crossings : ∀ᵐ p : ℝ × ℝ, |p.2| ≠ 1 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet {p : ℝ × ℝ | |p.2| ≠ 1})).mpr
  exact Eventually.of_forall (fun q => by
    filter_upwards [Measure.ae_ne volume (1 : ℝ), Measure.ae_ne volume (-1 : ℝ)] with u hu hnu
    intro he
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp he with hh | hh
    · exact hu hh
    · exact hnu hh)

private theorem integrable_finiteContourLagrangeJointTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (i : ι) {s t sign : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsign : |sign| = 1) (x y : ℝ) : Integrable (finiteContourLagrangeJointTerm a i s x t y sign) := by
  have hh := (integrable_heat_cauchy_contour_real hs hsign x (a i)).mul_prod
    (integrable_heat_inner_mul_finiteLagrange ht y univ (fun j => (a j : ℂ)) i)
  convert hh using 1
  funext p
  unfold finiteContourLagrangeJointTerm
  simp only [div_eq_mul_inv]
  ring

/-- Absolute integrability of the actual finite product integrand, including
its two locally integrable joint crossings. -/
theorem integrable_finiteSimpleContourIntegrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) {s t sign : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsign : |sign| = 1) (x y : ℝ) : Integrable (finiteSimpleContourIntegrand a s x t y sign) := by
  have hsum := integrable_finsetSum (univ : Finset ι)
    (fun i _ => integrable_finiteContourLagrangeJointTerm a i hs ht hsign x y)
  have hbare := integrable_heat_cauchy_joint hs ht hsign x y
  apply (hsum.add hbare).congr
  filter_upwards [ae_second_ne_crossings] with p hp
  exact (finiteSimpleContourIntegrand_partial_fractions a ha s x t y sign hsign p hp).symm

private theorem integral_finiteContourLagrangeJointTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (i : ι) (s x t y sign : ℝ) :
    (∫ p : ℝ × ℝ, finiteContourLagrangeJointTerm a i s x t y sign p) =
      (∫ q : ℝ, heat s (x : ℂ) (contourPoint sign q) /
        (contourPoint sign q - (a i : ℂ)) * contourTangent sign q) *
      (∫ u : ℝ, heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
        finiteLagrangeWeight univ (fun j => (a j : ℂ)) i (Complex.I * (u : ℂ))) := by
  have he : finiteContourLagrangeJointTerm a i s x t y sign = fun p : ℝ × ℝ =>
      (heat s (x : ℂ) (contourPoint sign p.1) /
        (contourPoint sign p.1 - (a i : ℂ)) * contourTangent sign p.1) *
      (heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) *
        finiteLagrangeWeight univ (fun j => (a j : ℂ)) i (Complex.I * (p.2 : ℂ))) := by
    funext p
    unfold finiteContourLagrangeJointTerm
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  simpa only [Measure.volume_eq_prod] using
    (integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun q : ℝ => heat s (x : ℂ) (contourPoint sign q) / (contourPoint sign q - (a i : ℂ)) * contourTangent sign q)
      (fun u : ℝ => heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
        finiteLagrangeWeight univ (fun j => (a j : ℂ)) i (Complex.I * (u : ℂ))))

/-- Absolutely integrable partial fractions inside the actual joint integral. -/
theorem integral_finiteSimpleContourIntegrand_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) {s t sign : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsign : |sign| = 1) (x y : ℝ) :
    (∫ p : ℝ × ℝ, finiteSimpleContourIntegrand a s x t y sign p) =
      (∑ i, (∫ q : ℝ, heat s (x : ℂ) (contourPoint sign q) /
        (contourPoint sign q - (a i : ℂ)) * contourTangent sign q) *
      (∫ u : ℝ, heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
        finiteLagrangeWeight univ (fun j => (a j : ℂ)) i (Complex.I * (u : ℂ)))) +
      ∫ p : ℝ × ℝ, finiteContourCrossingJointTerm s x t y sign p := by
  calc
    _ = ∫ p : ℝ × ℝ, (∑ i, finiteContourLagrangeJointTerm a i s x t y sign p) +
        finiteContourCrossingJointTerm s x t y sign p := by
      apply integral_congr_ae
      filter_upwards [ae_second_ne_crossings] with p hp
      exact finiteSimpleContourIntegrand_partial_fractions a ha s x t y sign hsign p hp
    _ = _ := by
      have hbare : Integrable (finiteContourCrossingJointTerm s x t y sign) :=
        integrable_heat_cauchy_joint hs ht hsign x y
      rw [integral_add (integrable_finsetSum univ (fun i _ => integrable_finiteContourLagrangeJointTerm a i hs ht hsign x y))
        hbare, integral_finsetSum univ (fun i _ => integrable_finiteContourLagrangeJointTerm a i hs ht hsign x y)]
      simp only [integral_finiteContourLagrangeJointTerm]

private theorem crossing_joint_inner_integral (s x t y sign u : ℝ) :
    (∫ q : ℝ, finiteContourCrossingJointTerm s x t y sign (q, u)) =
      -heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
      (∫ q : ℝ, heat s (x : ℂ) (contourPoint sign q) /
        (contourPoint sign q - Complex.I * (u : ℂ)) * contourTangent sign q) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun q => by
    unfold finiteContourCrossingJointTerm
    dsimp only
    rw [show Complex.I * (u : ℂ) - contourPoint sign q =
      -(contourPoint sign q - Complex.I * (u : ℂ)) by ring, inv_neg]
    simp only [div_eq_mul_inv]
    ring)

/-- The crossing part has exactly the negative of the added correction.
This equality uses absolute joint integrability before applying Fubini. -/
theorem integral_crossing_joint_difference {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ p : ℝ × ℝ, finiteContourCrossingJointTerm s x t y (-1) p) -
      (∫ p : ℝ × ℝ, finiteContourCrossingJointTerm s x t y 1 p) =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * residueCorrection s x t y := by
  have hm : Integrable (finiteContourCrossingJointTerm s x t y (-1)) :=
    integrable_heat_cauchy_joint hs ht (by norm_num : |(-1 : ℝ)| = 1) x y
  have hp : Integrable (finiteContourCrossingJointTerm s x t y 1) :=
    integrable_heat_cauchy_joint hs ht (by norm_num : |(1 : ℝ)| = 1) x y
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hm, integral_prod_symm _ hp,
    ← integral_sub hm.integral_prod_right hp.integral_prod_right]
  have he : (fun u : ℝ => (∫ q : ℝ, finiteContourCrossingJointTerm s x t y (-1) (q, u)) -
        ∫ q : ℝ, finiteContourCrossingJointTerm s x t y 1 (q, u)) =ᵐ[volume]
      (fun u => -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        (Ioc (-1 : ℝ) 1).indicator (fun u => heat s (x : ℂ) (Complex.I * (u : ℂ)) *
          heat t (-Complex.I * (y : ℂ)) (u : ℂ)) u) := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ), Measure.ae_ne volume (-1 : ℝ)] with u hu hnu
    have habs : |u| ≠ 1 := by
      intro hh
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hh with hh | hh
      · exact hu hh
      · exact hnu hh
    rw [crossing_joint_inner_integral, crossing_joint_inner_integral, ← mul_sub,
      fixedContour_heat_cauchy_imag hs x u habs]
    by_cases hui : |u| < 1
    · have hmem : u ∈ Ioc (-1 : ℝ) 1 := ⟨(abs_lt.mp hui).1, (abs_lt.mp hui).2.le⟩
      rw [ite_eq_left hui, indicator_of_mem hmem]
      ring
    · have hnot : u ∉ Ioc (-1 : ℝ) 1 := by
        intro hh
        have hlt : u < 1 := lt_of_le_of_ne hh.2 hu
        exact hui (abs_lt.mpr ⟨hh.1, hlt⟩)
      rw [ite_eq_right hui, indicator_of_notMem hnot, mul_zero, mul_zero]
  rw [integral_congr_ae he, integral_const_mul, integral_indicator measurableSet_Ioc,
    residueCorrection, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Exact fixed-contour finite analytic kernel, with its correction included.
This is a purely analytic identity; it makes no determinantal-probability assumption. -/
theorem finiteSimpleContour_integral_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    ((∫ p : ℝ × ℝ, finiteSimpleContourIntegrand a s x t y (-1) p) -
      (∫ p : ℝ × ℝ, finiteSimpleContourIntegrand a s x t y 1 p)) /
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) + residueCorrection s x t y =
      ∑ i, heat s (x : ℂ) (a i : ℂ) *
        (∫ u : ℝ, heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
          finiteLagrangeWeight univ (fun j => (a j : ℂ)) i (Complex.I * (u : ℂ))) := by
  let B (i : ι) := ∫ u : ℝ, heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
    finiteLagrangeWeight univ (fun j => (a j : ℂ)) i (Complex.I * (u : ℂ))
  let A (sign : ℝ) (i : ι) := ∫ q : ℝ, heat s (x : ℂ) (contourPoint sign q) /
    (contourPoint sign q - (a i : ℂ)) * contourTangent sign q
  let M : ℂ := (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
  have hM : M ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hsum : (∑ i, A (-1) i * B i) - (∑ i, A 1 i * B i) =
      M * ∑ i, heat s (x : ℂ) (a i : ℂ) * B i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    change ((∫ q : ℝ, heat s (x : ℂ) (contourPoint (-1) q) /
        (contourPoint (-1) q - (a i : ℂ)) * contourTangent (-1) q) -
      (∫ q : ℝ, heat s (x : ℂ) (contourPoint 1 q) /
        (contourPoint 1 q - (a i : ℂ)) * contourTangent 1 q)) * B i = _
    rw [fixedContour_heat_cauchy_real hs x (a i)]
    dsimp only [M]
    ring
  have hminus := integral_finiteSimpleContourIntegrand_decomposition a ha hs ht
    (by norm_num : |(-1 : ℝ)| = 1) x y
  have hplus := integral_finiteSimpleContourIntegrand_decomposition a ha hs ht
    (by norm_num : |(1 : ℝ)| = 1) x y
  have hcross := integral_crossing_joint_difference hs ht x y
  change ((∫ p, finiteSimpleContourIntegrand a s x t y (-1) p) -
      (∫ p, finiteSimpleContourIntegrand a s x t y 1 p)) / M + residueCorrection s x t y =
    ∑ i, heat s (x : ℂ) (a i : ℂ) * B i
  have hdiff : (∫ p, finiteSimpleContourIntegrand a s x t y (-1) p) -
      (∫ p, finiteSimpleContourIntegrand a s x t y 1 p) =
      M * (∑ i, heat s (x : ℂ) (a i : ℂ) * B i) - M * residueCorrection s x t y := by
    change _ = _ at hminus hplus
    change _ = -M * residueCorrection s x t y at hcross
    change (∫ p, finiteSimpleContourIntegrand a s x t y (-1) p) = (∑ i, A (-1) i * B i) + _ at hminus
    change (∫ p, finiteSimpleContourIntegrand a s x t y 1 p) = (∑ i, A 1 i * B i) + _ at hplus
    linear_combination hminus - hplus + hsum + hcross
  rw [hdiff]
  field_simp
  ring



theorem finiteProductContourIntegral_eq_finiteSimple (I : Finset ℤ) (a : ℤ → ℝ)
    (s x t y sign : ℝ) :
    finiteProductContourIntegral I a s x t y sign =
      ∫ p : ℝ × ℝ, finiteSimpleContourIntegrand (fun i : I => a i) s x t y sign p := by
  unfold finiteProductContourIntegral finiteSimpleContourIntegrand
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by
    dsimp only
    have hh := Finset.prod_coe_sort I (fun j : ℤ =>
      (Complex.I * (p.2 : ℂ) - (a j : ℂ)) / (contourPoint sign p.1 - (a j : ℂ)))
    rw [hh])

/-- Proposition 2.21's simple finite analytic kernel identification, including
zero nodes and the precise negative backward-heat term. The fixed-contour
crossing correction cancels the negative residue at `z=iu`. -/
theorem finiteProductKernel_eq_heat_lagrange (I : Finset ℤ) (a : ℤ → ℝ)
    (ha : Set.InjOn a (I : Set ℤ)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    finiteProductKernel I a s x t y =
      (∑ i : I, heat s (x : ℂ) (a i : ℂ) *
        (∫ u : ℝ, heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
          finiteLagrangeWeight univ (fun j : I => (a j : ℂ)) i (Complex.I * (u : ℂ)))) -
      backwardHeat s x t y := by
  have hasub : Function.Injective (fun i : I => a i) := by
    intro i j hij
    exact Subtype.ext (ha i.property j.property hij)
  unfold finiteProductKernel
  rw [finiteProductContourIntegral_eq_finiteSimple, finiteProductContourIntegral_eq_finiteSimple,
    finiteSimpleContour_integral_identity (fun i : I => a i) hasub hs ht x y]

/-- Polynomial-basis presentation of the finite fixed-contour identity. -/
theorem finiteProductKernel_eq_heat_lagrange_basis (I : Finset ℤ) (a : ℤ → ℝ)
    (ha : Set.InjOn a (I : Set ℤ)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    finiteProductKernel I a s x t y =
      (∑ i : I, heat s (x : ℂ) (a i : ℂ) *
        (∫ u : ℝ, heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
          (Lagrange.basis univ (fun j : I => (a j : ℂ)) i).eval (Complex.I * (u : ℂ)))) -
      backwardHeat s x t y := by
  simpa only [finiteLagrangeWeight_eq_eval_basis] using finiteProductKernel_eq_heat_lagrange I a ha hs ht x y

/-- Source-facing finite natural-data kernel identity, using the checked
canonical-to-characteristic-product bridge from Lemma 2.20. -/
theorem ExtendedInitial.extendedKernel_eq_heat_lagrange_of_naturalData {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (I : Finset ℤ) (a : ℤ → ℝ) (hmass : ξ.mass = countingMeasure I a)
    (ha : Set.InjOn a (I : Set ℤ)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    extendedKernel v s x t y =
      (∑ i : I, heat s (x : ℂ) (a i : ℂ) *
        (∫ u : ℝ, heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
          (Lagrange.basis univ (fun j : I => (a j : ℂ)) i).eval (Complex.I * (u : ℂ)))) -
      backwardHeat s x t y := by
  rw [v.extendedKernel_eq_finiteProductKernel_of_naturalData ξ hNat I a hmass]
  exact finiteProductKernel_eq_heat_lagrange_basis I a ha hs ht x y

end
end InfiniteDyson
