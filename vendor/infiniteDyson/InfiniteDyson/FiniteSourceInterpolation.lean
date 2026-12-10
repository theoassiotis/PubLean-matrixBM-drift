module

public import InfiniteDyson.FiniteCanonicalEmbedding
public import InfiniteDyson.InterpolationDenominators
public import InfiniteDyson.FiniteLagrangeDeterminant





@[expose] public section
open Filter MeasureTheory Set Finset Polynomial
open scoped BigOperators Topology ENNReal Classical

namespace InfiniteDyson
noncomputable section

/-- The actual finite exterior reciprocal sum with the source cutoff. -/
def finiteExteriorReciprocal {ι : Type*} (b : ℝ) (S : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ j ∈ S, if b < |a j| then (a j)⁻¹ else 0

/-- Finite labels give the exact stabilized exterior reciprocal integral. -/
theorem eventually_reciprocalPartial_eq_finiteExterior {ι : Type*} {b : ℝ}
    (v : ExtendedInitial b) (S : Finset ι) (a : ι → ℝ)
    (hroot : v.rootMeasure = ∑ j ∈ S, Measure.dirac (a j)) :
    ∀ᶠ R : ℕ in atTop,
      reciprocalPartial v.rootConfiguration b R = finiteExteriorReciprocal b S a := by
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (∑ j ∈ S, |a j|)
  apply eventually_atTop.mpr
  refine ⟨R₀, fun R hR => ?_⟩
  rw [reciprocalPartial_eq_integral_weight, ExtendedInitial.rootConfiguration_mass, hroot,
    integral_finsetSum_measure (fun j hj => integrable_dirac (by simp))]
  simp only [integral_dirac]
  apply Finset.sum_congr rfl
  intro j hj
  have hbound : |a j| ≤ (R : ℝ) :=
    (Finset.single_le_sum (fun l hl => abs_nonneg (a l)) hj).trans
      (hR₀.le.trans (by exact_mod_cast hR))
  simp only [reciprocalPartialWeight]
  by_cases ho : b < |a j|
  · rw [indicator_of_mem (show a j ∈ {y : ℝ | b < |y| ∧ |y| ≤ R} from ⟨ho, hbound⟩)]
    simp only [ite_eq_left ho]
  · rw [indicator_of_notMem (show a j ∉ {y : ℝ | b < |y| ∧ |y| ≤ R} from fun h => ho h.1)]
    simp only [ite_eq_right ho]

/-- The signed reciprocal coordinate sum equals the actual finite exterior
reciprocal sum, independently of the chosen linear embedding parameter. -/
theorem ExtendedInitial.signedTailSum_eq_finiteExterior {ι : Type*} {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (S : Finset ι) (a : ι → ℝ)
    (hroot : v.rootMeasure = ∑ j ∈ S, Measure.dirac (a j)) :
    (∑' j, v.posTail.value j) - (∑' j, v.negTail.value j) = finiteExteriorReciprocal b S a := by
  have hfin : IsFiniteMeasure v.rootMeasure := by rw [hroot]; infer_instance
  obtain ⟨hp, hn⟩ := v.eventually_zero_of_rootMeasure_univ_lt_top hfin.measure_univ_lt_top
  have htail := v.tendsto_reciprocalPartial_rootConfiguration hb hp hn
  have hfinite : Tendsto (reciprocalPartial v.rootConfiguration b) atTop
      (𝓝 (finiteExteriorReciprocal b S a)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_reciprocalPartial_eq_finiteExterior v S a hroot] with R hR
      exact hR.symm)
  exact tendsto_nhds_unique htail hfinite

/-- With zero Gaussian defect, changing the linear parameter multiplies the
entire canonical function by the expected nonvanishing exponential. -/
theorem ExtendedInitial.canonical_eq_exp_mul_withScalars {b : ℝ}
    (v : ExtendedInitial b) (hg2 : v.gamma2 = 0) (q : ℝ) (z : ℂ) :
    v.canonical z = Complex.exp (-((v.gamma1 - q : ℝ) : ℂ) * z) *
      (v.withScalars q 0 (by positivity)).canonical z := by
  have hzero : (v.withScalars q 0 (by positivity)).gamma2 = 0 := by
    simp only [ExtendedInitial.gamma2, ExtendedInitial.withScalars, ExtendedInitial.tailSquares,
      add_zero, sub_self]
  have he : Complex.exp (-(v.gamma1 : ℂ) * z) =
      Complex.exp (-((v.gamma1 - q : ℝ) : ℂ) * z) * Complex.exp (-(q : ℂ) * z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ExtendedInitial.canonical, hg2, hzero, Complex.ofReal_zero,
    zero_mul, zero_div, sub_zero]
  rw [he]
  dsimp only [ExtendedInitial.withScalars]
  ring

/-- Finite encoded canonical quotients with an arbitrary linear parameter.
Every root, including zero and repeated roots, is counted by its actual label. -/
theorem ExtendedInitial.canonical_ratio_eq_exp_mul_finiteProduct {ι : Type*} {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (hg2 : v.gamma2 = 0)
    (S : Finset ι) (a : ι → ℝ) (hroot : v.rootMeasure = ∑ j ∈ S, Measure.dirac (a j))
    (z w : ℂ) :
    v.canonical z / v.canonical w =
      Complex.exp (-((v.gamma1 - finiteExteriorReciprocal b S a : ℝ) : ℂ) * (z - w)) *
        ∏ j ∈ S, (z - (a j : ℂ)) / (w - (a j : ℂ)) := by
  let q := finiteExteriorReciprocal b S a
  let u := v.withScalars q 0 (by positivity)
  have huroot : u.rootMeasure = ∑ j ∈ S, Measure.dirac (a j) := hroot
  have hfin : IsFiniteMeasure u.rootMeasure := by rw [huroot]; infer_instance
  obtain ⟨hp, hn⟩ := u.eventually_zero_of_rootMeasure_univ_lt_top hfin.measure_univ_lt_top
  have hq : u.gamma1 = (∑' j, u.posTail.value j) - ∑' j, u.negTail.value j :=
    (u.signedTailSum_eq_finiteExterior hb S a huroot).symm
  have hu2 : u.gamma2 = 0 := by
    simp only [u, ExtendedInitial.gamma2, ExtendedInitial.withScalars, ExtendedInitial.tailSquares,
      add_zero, sub_self]
  have hmass : ((u.finiteRootMultiset hp hn).map Measure.dirac).sum =
      ((S.val.map a).map Measure.dirac).sum := by
    rw [← u.rootMeasure_eq_sum_finiteRootMultiset hp hn, huroot, Multiset.map_map]
    exact Finset.sum_eq_multiset_sum S (fun j => Measure.dirac (a j))
  have hroots : u.finiteRootMultiset hp hn = S.val.map a := sum_dirac_multiset_injective hmass
  have hratio := u.canonical_ratio_eq_finiteRootMultiset hp hn hq hu2 w z
  rw [hroots] at hratio
  simp only [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at hratio
  rw [v.canonical_eq_exp_mul_withScalars hg2 q z, v.canonical_eq_exp_mul_withScalars hg2 q w,
    mul_div_mul_comm, ← Complex.exp_sub]
  change _ * (u.canonical z / u.canonical w) = _
  rw [hratio]
  congr 2
  ring


/-- Every finite root label is an actual atom of its encoded counting measure. -/
theorem finiteRoot_atom_of_measure {n : ℕ} {b : ℝ} (v : ExtendedInitial b)
    (a : Fin n → ℝ) (hroot : v.rootMeasure = ∑ j, Measure.dirac (a j)) (i : Fin n) :
    0 < v.rootMeasure {a i} := by
  have he : (∑ j ∈ Finset.univ.erase i, Measure.dirac (a j)) + Measure.dirac (a i) =
      ∑ j, Measure.dirac (a j) :=
    Finset.sum_erase_add Finset.univ (fun j => Measure.dirac (a j)) (Finset.mem_univ i)
  have hle : Measure.dirac (a i) ≤ v.rootMeasure := by
    rw [hroot, ← he]
    exact Measure.le_add_left le_rfl
  exact lt_of_lt_of_le (by simp) (hle {a i})

/-- The selected abstract deletion is exactly erasure of the selected finite
root label, including a zero inner root. -/
theorem rootDeletedData_rootMeasure_eq_erase {n : ℕ} {b : ℝ} (v : ExtendedInitial b)
    (a : Fin n → ℝ) (hroot : v.rootMeasure = ∑ j, Measure.dirac (a j))
    (i : Fin n) (hi : 0 < v.rootMeasure {a i}) :
    (rootDeletedData v (a i) hi).rootMeasure = ∑ j ∈ Finset.univ.erase i, Measure.dirac (a j) := by
  have he : (∑ j ∈ Finset.univ.erase i, Measure.dirac (a j)) + Measure.dirac (a i) =
      ∑ j, Measure.dirac (a j) := Finset.sum_erase_add Finset.univ (fun j => Measure.dirac (a j)) (Finset.mem_univ i)
  rw [(rootDeletedData_isEmbedding v (a i) hi).1, hroot, ← he, Measure.add_sub_cancel]




def sourceRootInterpolation {b : ℝ} (v : ExtendedInitial b) (x : ℝ)
    (hx : 0 < v.rootMeasure {x}) (z : ℂ) : ℂ :=
  if b < |x| then Complex.exp (z / (x : ℂ) - 1) * rootInterpolation v x hx z
  else rootInterpolation v x hx z

theorem sourceRootInterpolation_inner {b : ℝ} (v : ExtendedInitial b) (x : ℝ)
    (hx : 0 < v.rootMeasure {x}) (hin : |x| < b) (z : ℂ) :
    sourceRootInterpolation v x hx z = rootInterpolation v x hx z := by
  exact ite_eq_right (not_lt_of_ge hin.le)

theorem sourceRootInterpolation_outer {b : ℝ} (v : ExtendedInitial b) (x : ℝ)
    (hx : 0 < v.rootMeasure {x}) (hout : b < |x|) (z : ℂ) :
    sourceRootInterpolation v x hx z = Complex.exp (z / (x : ℂ) - 1) * rootInterpolation v x hx z := by
  exact ite_eq_left hout

theorem sourceRootInterpolation_cutoff_ne {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) (x : ℝ)
    (hx : 0 < v.rootMeasure {x}) : |x| ≠ b := by
  intro he
  rw [v.rootMeasure_singleton_eq_zero_at_cutoff hb he] at hx
  exact lt_irrefl _ hx

/-- Equivalent inner-first source convention, with its exact strict cutoff. -/
theorem sourceRootInterpolation_eq_inner_first {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b)
    (x : ℝ) (hx : 0 < v.rootMeasure {x}) (z : ℂ) :
    sourceRootInterpolation v x hx z =
      if |x| < b then rootInterpolation v x hx z
      else Complex.exp (z / (x : ℂ) - 1) * rootInterpolation v x hx z := by
  have hn := sourceRootInterpolation_cutoff_ne v hb x hx
  by_cases ho : b < |x|
  · simp only [sourceRootInterpolation, ite_eq_left ho, ite_eq_right (not_lt_of_ge ho.le)]
  · have hi : |x| < b := lt_of_le_of_ne (le_of_not_gt ho) hn
    simp only [sourceRootInterpolation, ite_eq_right ho, ite_eq_left hi]

/-- The zero root is an inner root, with no division-by-zero exponential. -/
theorem sourceRootInterpolation_zero {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b)
    (hx : 0 < v.rootMeasure {0}) (z : ℂ) :
    sourceRootInterpolation v 0 hx z = rootInterpolation v 0 hx z :=
  sourceRootInterpolation_inner v 0 hx (by simpa only [abs_zero] using hb) z

/-- The bare deleted quotient has exactly the reciprocal sum of the erased
finite roots as its linear exponential parameter. -/
theorem rootInterpolation_eq_exp_mul_finiteLagrange {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (a : Fin n → ℝ)
    (hroot : v.rootMeasure = ∑ j, Measure.dirac (a j))
    (i : Fin n) (hi : 0 < v.rootMeasure {a i}) (z : ℂ) :
    rootInterpolation v (a i) hi z =
      Complex.exp (-((v.gamma1 - finiteExteriorReciprocal b (Finset.univ.erase i) a : ℝ) : ℂ) *
        (z - (a i : ℂ))) * (Lagrange.basis Finset.univ (fun j => (a j : ℂ)) i).eval z := by
  have hroot' := rootDeletedData_rootMeasure_eq_erase v a hroot i hi
  have he := (rootDeletedData v (a i) hi).canonical_ratio_eq_exp_mul_finiteProduct hb
    (rootDeletedData_minorant v (a i) hi).gamma2_zero (Finset.univ.erase i) a hroot' z (a i)
  simpa only [rootInterpolation, (rootDeletedData_minorant v (a i) hi).gamma1_eq,
    finiteLagrange_eval] using he

/-- Equation (4.12): the full finite source factor is the common exponential
shift of the normalized Lagrange polynomial. The identity also respects the
totalized quotient for repeated labels. Distinctness gives the usual normalized
simple-root interpolation, including at a zero inner root. -/
theorem sourceRootInterpolation_eq_exp_mul_finiteLagrange {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (a : Fin n → ℝ)
    (hroot : v.rootMeasure = ∑ j, Measure.dirac (a j))
    (i : Fin n) (hi : 0 < v.rootMeasure {a i}) (z : ℂ) :
    sourceRootInterpolation v (a i) hi z =
      Complex.exp (-((v.gamma1 - finiteExteriorReciprocal b Finset.univ a : ℝ) : ℂ) *
        (z - (a i : ℂ))) * (Lagrange.basis Finset.univ (fun j => (a j : ℂ)) i).eval z := by
  have hsum : finiteExteriorReciprocal b (Finset.univ.erase i) a +
      (if b < |a i| then (a i)⁻¹ else 0) = finiteExteriorReciprocal b Finset.univ a :=
    Finset.sum_erase_add Finset.univ (fun j => if b < |a j| then (a j)⁻¹ else 0) (Finset.mem_univ i)
  unfold sourceRootInterpolation
  rw [rootInterpolation_eq_exp_mul_finiteLagrange v hb a hroot i hi]
  by_cases ho : b < |a i|
  · rw [ite_eq_left ho] at hsum ⊢
    have ha0 : a i ≠ 0 := by
      intro h
      rw [h, abs_zero] at ho
      exact not_lt_of_ge hb.le ho
    have haC : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    have hsumC := congrArg (fun r : ℝ => (r : ℂ)) hsum
    push_cast at hsumC
    rw [← hsumC]
    field_simp
    ring
  · rw [ite_eq_right ho] at hsum ⊢
    simp only [add_zero] at hsum
    rw [hsum]


/-- The natural finite linear parameter is precisely the source exterior
reciprocal sum `p_b(η)`, in any finite labelled enumeration. -/
theorem ExtendedInitial.gamma1_eq_finiteExterior_of_naturalData {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (a : Fin n → ℝ) (hmass : ξ.mass = ∑ j, Measure.dirac (a j)) :
    v.gamma1 = finiteExteriorReciprocal b Finset.univ a := by
  have hfin : IsFiniteMeasure ξ.mass := by rw [hmass]; infer_instance
  exact (v.gamma1_eq_signed_sum_of_naturalData ξ hNat hfin).trans
    (v.signedTailSum_eq_finiteExterior hNat.1.1 Finset.univ a (hNat.2.2.1.1.trans hmass))

/-- Source (4.12) for any prescribed-r embedding of finite natural data.
The natural datum's linear coordinate is the exact `p_b(η)`. -/
theorem sourceRootInterpolation_eq_finiteLagrange_of_naturalData {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (a : Fin n → ℝ) (hmass : ξ.mass = ∑ j, Measure.dirac (a j))
    (w : ExtendedInitial b) (r : ℝ) (hw : w.IsEmbedding ξ.mass r)
    (i : Fin n) (hi : 0 < w.rootMeasure {a i}) (z : ℂ) :
    sourceRootInterpolation w (a i) hi z =
      Complex.exp (-((r - v.gamma1 : ℝ) : ℂ) * (z - (a i : ℂ))) *
        (Lagrange.basis Finset.univ (fun j => (a j : ℂ)) i).eval z := by
  have h := sourceRootInterpolation_eq_exp_mul_finiteLagrange w hNat.1.1 a
    (hw.1.trans hmass) i hi z
  rw [hw.2.1, ← v.gamma1_eq_finiteExterior_of_naturalData ξ hNat a hmass] at h
  exact h

/-- The usual prescribed-r scalar replacement satisfies exactly the same
finite source formula. -/
theorem sourceRootInterpolation_withScalars_of_naturalData {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (a : Fin n → ℝ) (hmass : ξ.mass = ∑ j, Measure.dirac (a j))
    (r : ℝ) (i : Fin n)
    (hi : 0 < (v.withScalars r 0 (by positivity)).rootMeasure {a i}) (z : ℂ) :
    sourceRootInterpolation (v.withScalars r 0 (by positivity)) (a i) hi z =
      Complex.exp (-((r - v.gamma1 : ℝ) : ℂ) * (z - (a i : ℂ))) *
        (Lagrange.basis Finset.univ (fun j => (a j : ℂ)) i).eval z := by
  apply sourceRootInterpolation_eq_finiteLagrange_of_naturalData v ξ hNat a hmass
    (v.withScalars r 0 (by positivity)) r
  refine ⟨hNat.2.2.1.1, rfl, ?_⟩
  simp only [ExtendedInitial.gamma2, ExtendedInitial.withScalars, ExtendedInitial.tailSquares,
    add_zero, sub_self]

/-- Natural finite source factors are exactly their Lagrange polynomials. The
outer exponential is essential for this identity. -/
theorem sourceRootInterpolation_natural_eq_finiteLagrange {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (a : Fin n → ℝ) (hmass : ξ.mass = ∑ j, Measure.dirac (a j))
    (i : Fin n) (hi : 0 < v.rootMeasure {a i}) (z : ℂ) :
    sourceRootInterpolation v (a i) hi z =
      (Lagrange.basis Finset.univ (fun j => (a j : ℂ)) i).eval z := by
  simpa only [sub_self, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul] using
    sourceRootInterpolation_eq_finiteLagrange_of_naturalData v ξ hNat a hmass v v.gamma1
      hNat.2.2.1 i hi z

/-- At distinct finite roots the full factor has the required unit
normalization, including when the selected root is zero. -/
theorem sourceRootInterpolation_finite_at_root {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (a : Fin n → ℝ) (ha : Function.Injective a)
    (hroot : v.rootMeasure = ∑ j, Measure.dirac (a j))
    (i : Fin n) (hi : 0 < v.rootMeasure {a i}) :
    sourceRootInterpolation v (a i) hi (a i : ℂ) = 1 := by
  rw [sourceRootInterpolation_eq_exp_mul_finiteLagrange v hb a hroot i hi]
  simp only [sub_self, mul_zero, Complex.exp_zero, one_mul]
  exact Lagrange.eval_basis_self (fun j hj k hk he => ha (Complex.ofReal_injective he)) (Finset.mem_univ i)


/-- Factoring the finite common exponential out of an interpolation determinant
uses both row and column factors; the initial nodes occur only through their
sum. This is deterministic complex algebra in every dimension. -/
theorem det_exp_shift_finiteLagrange {n : ℕ} (a z : Fin n → ℂ) (c : ℂ) :
    (Matrix.of (fun i j : Fin n => Complex.exp (-c * (z j - a i)) *
      (Lagrange.basis Finset.univ a i).eval (z j))).det =
      Complex.exp (-c * ∑ j, (z j - a j)) *
        (Matrix.of (fun i j : Fin n => (Lagrange.basis Finset.univ a i).eval (z j))).det := by
  have he (i j : Fin n) : Complex.exp (-c * (z j - a i)) =
      Complex.exp (c * a i) * Complex.exp (-c * z j) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  have hm : (Matrix.of (fun i j : Fin n =>
      (Complex.exp (c * a i) * Complex.exp (-c * z j)) *
        (Lagrange.basis Finset.univ a i).eval (z j))) =
      Matrix.of (fun i j : Fin n => Complex.exp (c * a i) *
        (Complex.exp (-c * z j) * (Lagrange.basis Finset.univ a i).eval (z j))) := by
    ext i j
    exact mul_assoc _ _ _
  have hr := Matrix.det_mul_column (fun i => Complex.exp (c * a i))
    (Matrix.of (fun i j : Fin n => Complex.exp (-c * z j) *
      (Lagrange.basis Finset.univ a i).eval (z j)))
  have hc := Matrix.det_mul_row (fun j => Complex.exp (-c * z j))
    (Matrix.of (fun i j : Fin n => (Lagrange.basis Finset.univ a i).eval (z j)))
  simp only [Matrix.of_apply] at hr hc
  rw [hm, hr, hc, ← Complex.exp_sum, ← Complex.exp_sum, ← mul_assoc, ← Complex.exp_add]
  have harg : (∑ i, c * a i) + (∑ j, -c * z j) = -c * ∑ j, (z j - a j) := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [harg]

/-- The full source interpolation determinant has the exact common-drift
exponential multiplying the ordinary finite Lagrange determinant. -/
theorem det_sourceRootInterpolation_eq_exp_mul_finiteLagrange {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (a : Fin n → ℝ)
    (hroot : v.rootMeasure = ∑ j, Measure.dirac (a j))
    (hi : ∀ i, 0 < v.rootMeasure {a i}) (z : Fin n → ℂ) :
    (Matrix.of (fun i j : Fin n => sourceRootInterpolation v (a i) (hi i) (z j))).det =
      Complex.exp (-((v.gamma1 - finiteExteriorReciprocal b Finset.univ a : ℝ) : ℂ) *
        ∑ j, (z j - (a j : ℂ))) *
        (Matrix.of (fun i j : Fin n =>
          (Lagrange.basis Finset.univ (fun k => (a k : ℂ)) i).eval (z j))).det := by
  simp_rw [sourceRootInterpolation_eq_exp_mul_finiteLagrange v hb a hroot]
  exact det_exp_shift_finiteLagrange _ _ _

/-- Natural finite data turn the full source determinant into precisely the
weighted polynomial determinant used by the common-drift Brownian identity. -/
theorem det_sourceRootInterpolation_of_naturalData {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (a : Fin n → ℝ) (hmass : ξ.mass = ∑ j, Measure.dirac (a j))
    (w : ExtendedInitial b) (r : ℝ) (hw : w.IsEmbedding ξ.mass r)
    (hi : ∀ i, 0 < w.rootMeasure {a i}) (z : Fin n → ℂ) :
    (Matrix.of (fun i j : Fin n => sourceRootInterpolation w (a i) (hi i) (z j))).det =
      Complex.exp (-((r - v.gamma1 : ℝ) : ℂ) * ∑ j, (z j - (a j : ℂ))) *
        (Matrix.of (fun i j : Fin n =>
          (Lagrange.basis Finset.univ (fun k => (a k : ℂ)) i).eval (z j))).det := by
  have h := det_sourceRootInterpolation_eq_exp_mul_finiteLagrange w hNat.1.1 a
    (hw.1.trans hmass) hi z
  rw [hw.2.1, ← v.gamma1_eq_finiteExterior_of_naturalData ξ hNat a hmass] at h
  exact h

end
end InfiniteDyson
