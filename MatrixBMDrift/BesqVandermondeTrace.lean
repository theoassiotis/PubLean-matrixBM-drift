module

public import MatrixBMDrift.BesqVandermondePaths
public import MatrixBMDrift.BesqSemigroup
public import InterlacingDiffusions.Analysis.BrownianEntranceGapMomentScaling

/-! The central noncolliding BESQ transition projects to an ordinary BESQ
trace. Exponential tilting rescales the scalar starting points and time
before the Vandermonde harmonicity calculation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace MatrixBMDrift

/-- A terminal scalar Laplace weight changes the BESQ time and start by
the same factors in every determinant row. -/
theorem besqDensity_laplace_rescale (ν u x y : ℝ) (hy : 0 ≤ y)
    (t s : Time) (ht : 0 < t) (c : ℝ) (hc : 0 < c)
    (hcs : (s:ℝ) = (t:ℝ)/c) (hcval : c = 1+2*(t:ℝ)*u) :
    Real.exp (-u*y) * besqDensity ν t x y =
      (c^(-ν-1) * Real.exp (-u*x/c)) * besqDensity ν s (x/c^2) y := by
  have ht' : 0 < (t:ℝ) := NNReal.coe_pos.mpr ht
  have hscale : y / ((t:ℝ)/c) = c * (y/(t:ℝ)) := by
    field_simp [hc.ne',ht'.ne']
  have harg : (x/c^2)*y / ((t:ℝ)/c)^2 = x*y/(t:ℝ)^2 := by
    field_simp [hc.ne',ht'.ne']
  have hpref : (2 * ((t:ℝ)/c))⁻¹ = c * (2*(t:ℝ))⁻¹ := by
    field_simp [hc.ne',ht'.ne']
  have hpow : c^(-ν-1) * c^ν * c = 1 := by
    rw [← Real.rpow_add hc]
    rw [show -ν-1+ν = (-1:ℝ) by ring, Real.rpow_neg_one, inv_mul_cancel₀ hc.ne']
  have hexp : -u*x/c + -(x/c^2+y)/(2*((t:ℝ)/c)) =
      -u*y + -(x+y)/(2*(t:ℝ)) := by
    field_simp [hc.ne', ht'.ne']
    rw [hcval]
    ring
  unfold besqDensity
  rw [hcs,harg,hscale,Real.mul_rpow hc.le (div_nonneg hy ht'.le),hpref]
  calc
    _ = (2*(t:ℝ))⁻¹ * (y/(t:ℝ))^ν *
        Real.exp (-u*y + -(x+y)/(2*(t:ℝ))) * besselSeries ν (x*y/(t:ℝ)^2) := by
      rw [Real.exp_add]
      ring
    _ = _ := by
      rw [← hexp, Real.exp_add]
      linear_combination -((2*(t:ℝ))⁻¹ * (y/(t:ℝ))^ν * Real.exp (-u*x/c) *
        Real.exp (-(x/c^2+y)/(2*((t:ℝ)/c))) * besselSeries ν (x*y/(t:ℝ)^2)) * hpow

private theorem trace_laplace_det {n : ℕ} (ν u : ℝ) (t s : Time) (ht : 0 < t)
    (c : ℝ) (hc : 0 < c) (hcs : (s:ℝ) = (t:ℝ)/c) (hcval : c = 1+2*(t:ℝ)*u)
    (x y : Row n) (hy : ∀ i, 0 ≤ y i) :
    Real.exp (-u * ∑ i, y i) * (Matrix.of fun i j => besqDensity ν t (x i) (y j)).det =
      (c^(-ν-1))^n * Real.exp (-u*(∑ i, x i)/c) *
        (Matrix.of fun i j => besqDensity ν s (x i/c^2) (y j)).det := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => besqDensity ν t (x i) (y j)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => besqDensity ν s (x i/c^2) (y j)
  let w (j : Fin n) := Real.exp (-u * y j)
  let v (i : Fin n) := c^(-ν-1) * Real.exp (-u*x i/c)
  have hm : (Matrix.of fun i j => w j * A i j) = Matrix.of (fun i j => v i * B i j) := by
    ext i j
    exact besqDensity_laplace_rescale ν u (x i) (y j) (hy j) t s ht c hc hcs hcval
  have hdet := congrArg Matrix.det hm
  rw [Matrix.det_mul_row, Matrix.det_mul_column] at hdet
  have hw : ∏ i, w i = Real.exp (-u * ∑ i, y i) := by
    rw [← Real.exp_sum]
    congr 1
    exact (Finset.mul_sum ..).symm
  have hv : ∏ i, v i = (c^(-ν-1))^n * Real.exp (-u*(∑ i, x i)/c) := by
    unfold v
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [hw,hv] at hdet
  exact hdet

/-- Exact Laplace transform of the trace of the normalized central spectral
transition at any strict nonnegative start. The exponent uses the triangular
degree of the Vandermonde, so this is valid at every real BESQ index ν ≥ 0. -/
theorem integral_centralSpectralDensity_trace_laplace {n : ℕ} {ν u : ℝ}
    (hν : 0 ≤ ν) (hu : 0 ≤ u) (t : Time) (ht : 0 < t)
    (x : Row n) (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    let c := 1+2*(t:ℝ)*u
    (∫ y in positiveChamber n, Real.exp (-u * ∑ i, y i) * centralSpectralDensity ν t x y) =
      (c^(-ν-1))^n * Real.exp (-u*(∑ i, x i)/c) *
        (∏ i : Fin n, ((c^2)⁻¹)^i.val) := by
  dsimp only
  let c : ℝ := 1+2*(t:ℝ)*u
  have hc : 0 < c := by dsimp [c]; positivity
  let cNN : ℝ≥0 := ⟨c,hc.le⟩
  let s : Time := t / cNN
  have hs : 0 < s := div_pos ht (NNReal.coe_pos.mp (show 0 < (cNN : ℝ) from hc))
  have hcs : (s:ℝ) = (t:ℝ)/c := NNReal.coe_div t cNN
  let q : Row n := fun i => x i/c^2
  have hq : StrictMono q := hx.div_const (pow_pos hc _)
  have hq0 (i : Fin n) : 0 ≤ q i := div_nonneg (hx0 i) (sq_nonneg _)
  let A := (c^(-ν-1))^n * Real.exp (-u*(∑ i, x i)/c) *
    (∏ i : Fin n, ((c^2)⁻¹)^i.val)
  have hV : InterlacingDiffusions.vandermonde q =
      (∏ i : Fin n, ((c^2)⁻¹)^i.val) * InterlacingDiffusions.vandermonde x := by
    simpa only [q, div_eq_inv_mul] using
      InterlacingDiffusions.brownian_gap_vandermonde_scale ((c^2)⁻¹) x
  have he : (fun y : Row n => Real.exp (-u * ∑ i, y i) * centralSpectralDensity ν t x y)
      =ᵐ[volume.restrict (positiveChamber n)] (fun y => A * centralSpectralDensity ν s q y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    rw [centralSpectralDensity_eq_vandermonde_ratio _ _ hx hy.2,
      centralSpectralDensity_eq_vandermonde_ratio _ _ hq hy.2]
    have hDet := trace_laplace_det ν u t s ht c hc hcs rfl x y (fun i => (hy.1 i).le)
    rw [← mul_div_assoc, ← mul_assoc, hDet]
    unfold A
    change _ = _ * (((Matrix.of fun i j => besqDensity ν s (x i/c^2) (y j)).det *
      InterlacingDiffusions.vandermonde y) / InterlacingDiffusions.vandermonde q)
    generalize (Matrix.of fun i j => besqDensity ν s (x i/c^2) (y j)).det = d
    field_simp [(InterlacingDiffusions.vandermonde_pos hx).ne',
      (InterlacingDiffusions.vandermonde_pos hq).ne']
    rw [hV]
    simp only [one_div]
    ac_rfl
  rw [integral_congr_ae he, integral_const_mul,
    integral_centralSpectralDensity_eq_one_of_strictMono hν s hs hq hq0, mul_one]


private theorem two_mul_sum_fin_val (n : ℕ) :
    2 * (∑ i : Fin n, (i.val : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    linarith only [ih]

private theorem trace_power {n : ℕ} (ν c : ℝ) (hc : 0 < c) :
    (c^(-ν-1))^n * (∏ i : Fin n, ((c^2)⁻¹)^i.val) =
      c^(-(n:ℝ)*(ν+n)) := by
  have h (i : Fin n) : ((c^2)⁻¹)^i.val = c^(-2 * (i.val : ℝ)) := by
    rw [Real.rpow_mul_natCast hc.le, show (-2:ℝ) = -(2:ℝ) by ring,
      Real.rpow_neg hc.le]
    norm_num
  simp_rw [h]
  rw [← Real.rpow_sum_of_pos hc, ← Real.rpow_mul_natCast hc.le, ← Real.rpow_add hc,
    ← Finset.mul_sum]
  congr 1
  nlinarith only [two_mul_sum_fin_val n]

/-- At any positive time the trace of the normalized central noncolliding
BESQ transition has the scalar BESQ transition of index
`n (ν + n) - 1` at the original trace. -/
theorem besqVandermondeKernel_map_trace {n : ℕ} (hn : 0 < n) {ν : ℝ}
    (hν : 0 ≤ ν) (t : Time) (ht : 0 < t) (x : Chamber n) :
    (besqVandermondeKernel n ν t x).map (fun y => ∑ i, y.val i) =
      besqTransition ((n:ℝ)*(ν+n)-1) t (∑ i, x.val i) := by
  let m : ℝ := n
  have hm : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast (show 1 ≤ n by omega)
  let idx : ℝ := m*(ν+m)-1
  have hi : 0 ≤ idx := by
    dsimp [idx]
    nlinarith only [hm, hν]
  have hx : 0 ≤ ∑ i, x.val i := Finset.sum_nonneg (fun i _ => (x.property.1 i).le)
  let trace : Row n → ℝ := fun y => ∑ i, y i
  have htrace : Measurable trace := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have htrace₁ : Measurable (fun y : Chamber n => trace y.val) :=
    htrace.comp measurable_subtype_coe
  let μ := besqVandermondeKernel n ν t x
  have hMarkov := isMarkovKernel_besqVandermondeKernel n hν t ht
  have : IsProbabilityMeasure μ := hMarkov.isProbabilityMeasure x
  have : IsProbabilityMeasure (besqTransition idx t (trace x.val)) :=
    (isMarkovKernel_besqTransition hi t).isProbabilityMeasure _
  change μ.map (fun y => trace y.val) = besqTransition idx t (trace x.val)
  apply measure_eq_of_laplace_nonneg
  · rw [ae_map_iff htrace₁.aemeasurable (show MeasurableSet {y : ℝ | 0 ≤ y} from measurableSet_Ici)]
    exact Eventually.of_forall fun y => Finset.sum_nonneg fun i _ => (y.property.1 i).le
  · exact ae_nonneg_besqTransition hi hx t
  intro u hu
  let f : Row n → ℝ := fun y => Real.exp (-u * trace y)
  have hf : Measurable f := Real.continuous_exp.measurable.comp (measurable_const.mul htrace)
  have hd := besqVandermondeKernel_map_hasDensityOn hν t ht x
  change (∫⁻ z, ENNReal.ofReal (Real.exp (-u*z)) ∂μ.map (trace ∘ Subtype.val)) = _
  rw [← Measure.map_map htrace measurable_subtype_coe,
    lintegral_map (by fun_prop) htrace, hd.2.2, densityOn,
    lintegral_withDensity_eq_lintegral_mul₀' hd.1.ennreal_ofReal hf.ennreal_ofReal.aemeasurable,
    lintegral_besqTransition_laplace hi hx hu t ht]
  let ρ := volume.restrict (positiveChamber n)
  have hInt : Integrable (fun y => f y * centralSpectralDensity ν t x.val y) ρ := by
    have h0 := integrableOn_centralSpectralDensity_of_strictMono hν t ht
      x.property.2 (fun i => (x.property.1 i).le)
    apply h0.mono' (hf.aemeasurable.aestronglyMeasurable.mul h0.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume)
      (isOpen_orderedIn isOpen_Ioi).measurableSet, hd.2.1] with y hy hdy
    have hfy : f y ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
        (Finset.sum_nonneg fun i _ => (hy.1 i).le))
    change ‖f y * centralSpectralDensity ν t x.val y‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hdy)]
    exact mul_le_of_le_one_left hdy hfy
  have he : (fun y => ENNReal.ofReal (centralSpectralDensity ν t x.val y) *
         ENNReal.ofReal (f y)) =ᵐ[ρ] (fun y =>
      ENNReal.ofReal (f y * centralSpectralDensity ν t x.val y)) := by
    filter_upwards [hd.2.1] with y hy
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  simp only [Pi.mul_apply]
  change (∫⁻ y, ENNReal.ofReal (centralSpectralDensity ν t x.val y) *
      ENNReal.ofReal (f y) ∂ρ) = _
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal hInt]
  · rw [integral_centralSpectralDensity_trace_laplace hν hu t ht _ x.property.2
      (fun i => (x.property.1 i).le)]
    congr 1
    let c : ℝ := 1+2*(t:ℝ)*u
    have hc : 0 < c := by dsimp [c]; positivity
    change (c^(-ν-1))^n * Real.exp (-u*(∑ i, x.val i)/c) *
        (∏ i : Fin n, ((c^2)⁻¹)^i.val) =
      c^(-idx-1) * Real.exp (-(∑ i, x.val i)*u/c)
    rw [mul_right_comm, trace_power ν c hc]
    congr 2 <;> (try dsimp [idx, m]) <;> ring
  · exact hd.2.1.mono fun y hy => mul_nonneg (Real.exp_pos _).le hy


/-- Summing the coordinates of the central chamber path gives an ordinary
scalar BESQ Markov process. The identity holds from every strict start
on the original probability space and includes time zero. -/
theorem HasMarkovLaw.besqVandermonde_trace {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} (hn : 0 < n)
    {ν : ℝ} (hν : 0 ≤ ν) {x : Chamber n}
    (S : BesqKilledPathSource (Ω := Ω) n ν x)
    {P : Measure Ξ} {X : Time → Ξ → Chamber n}
    (h : HasMarkovLaw P X (S.doobSemigroup hν)) :
    ∃ hidx : 0 ≤ (n:ℝ)*(ν+n)-1,
      HasMarkovLaw P (fun t ω => ∑ i, (X t ω).val i)
        (besqMarkovSemigroup ((n:ℝ)*(ν+n)-1) hidx) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hidx : 0 ≤ (n:ℝ)*(ν+n)-1 := by nlinarith only [hn', hν]
  refine ⟨hidx, ?_⟩
  let tr : Chamber n → ℝ := fun y => ∑ i, y.val i
  have htr : Measurable tr :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_subtype_coe
  have hP (t : Time) (y : Chamber n) :
      ((S.doobSemigroup hν).kernel t y).map tr =
        (besqMarkovSemigroup ((n:ℝ)*(ν+n)-1) hidx).kernel t (tr y) := by
    by_cases ht : t = 0
    · subst t
      rw [MarkovSemigroup.zero, MarkovSemigroup.zero, Kernel.id_apply, Kernel.id_apply,
        Measure.map_dirac' htr]
    · change _ = besqTransition _ t _
      rw [S.doobSemigroup_kernel_pos hν t (pos_iff_ne_zero.mpr ht)]
      exact besqVandermondeKernel_map_trace hn hν t (pos_iff_ne_zero.mpr ht) y
  change HasMarkovLaw P (fun t ω => tr (X t ω)) _
  refine ⟨h.1, fun t => htr.comp (h.2.1 t), ?_⟩
  intro s t A D hA hD
  have hsub : naturalPast (fun t ω => tr (X t ω)) s ≤ naturalPast X s := by
    apply iSup_le
    intro u
    exact (MeasurableSpace.comap_le_comap_of_eq_comp tr htr rfl).trans <|
      le_iSup (fun v : Set.Iic s => MeasurableSpace.comap (X v) inferInstance) u
  have heq (ω : Ξ) :
      (besqMarkovSemigroup ((n:ℝ)*(ν+n)-1) hidx).kernel t (tr (X s ω)) D =
        (S.doobSemigroup hν).kernel t (X s ω) (tr ⁻¹' D) := by
    rw [← hP, Measure.map_apply htr hD]
  change P (A ∩ X (s+t) ⁻¹' tr ⁻¹' D) = _
  simpa only [heq] using h.2.2 s t A (tr ⁻¹' D) (hsub _ hA) (htr hD)

end MatrixBMDrift
