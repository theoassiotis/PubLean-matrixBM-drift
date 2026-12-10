module

public import MatrixBMDrift.AppendixAGlobalConditionedLampertiTensor
public import MatrixBMDrift.AppendixAGlobalConditionedStoppedComplexTensor
public import MatrixBMDrift.AppendixAGlobalConditionedExponentialMartingale
public import MatrixBMDrift.AppendixAGlobalConditionedBrownianCharacterizationSpectral

/-! The actual stopped Brownian characteristic martingales in Lamperti
coordinates on compact chamber charts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

namespace MatrixBMDrift

private theorem appendix_minClock_adapted {n : ℕ} (q : EnsemblePath n → Time)
    (hq : IsStoppingTime (appendixObservationFiltration n) (fun w => (q w : WithTop Time)))
    {X : Time → EnsemblePath n → ℂ}
    (hXa : StronglyAdapted (appendixObservationFiltration n) X)
    (hXc : ∀ w, Continuous (fun t => X t w)) :
    StronglyAdapted (appendixObservationFiltration n) (fun t w => X (min t (q w)) w) := by
  have he : (fun t w => X (min t (q w)) w) = stoppedProcess X (fun w => (q w : WithTop Time)) := by
    funext t w
    simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  rw [he]
  exact hXa.stoppedProcess hXc hq

private theorem appendix_primitive_exp_rate (c a : ℝ) (g : ℝ → ℝ) (r : Time)
    (hg : IntervalIntegrable g volume 0 (r : ℝ)) :
    Complex.exp (-(∫ z in (0 : ℝ)..(r : ℝ), -(c : ℂ) + (g z : ℂ) * Complex.I)) *
        Complex.exp ((a : ℂ) * Complex.I) =
      Complex.exp ((c * (r : ℝ) : ℝ) + ((a - ∫ z in (0 : ℝ)..(r : ℝ), g z : ℝ) : ℂ) * Complex.I) := by
  have hgc : IntervalIntegrable (fun z => (g z : ℂ)) volume 0 (r : ℝ) :=
    ⟨Complex.ofRealCLM.integrable_comp hg.1,Complex.ofRealCLM.integrable_comp hg.2⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const (hgc.mul_const _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    ← Complex.exp_add]
  congr 1
  simp only [sub_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

/-- Under eternal conditioning, each compact-exit cutoff of the exact
drift-corrected Lamperti characteristic process has a true martingale
version in the original natural history. All stops and times are literal. -/
theorem DiffusionFamily.IsAdmissible.exists_appendixConditioned_stopped_lamperti_spectral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u θ : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let B := fun t w i => appendixRecoveredBrownian D rate x i t w
    let q := appendixCompactExit K observe T
    ∃ M : Time → EnsemblePath n → ℂ,
      Martingale M (appendixObservationFiltration n) Q ∧
      (∀ᵐ w ∂Q, ∀ t, M t w = appendixBrownianSpectralProcess B θ (min t (q w)) w) := by
  dsimp only
  classical
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  let q := appendixCompactExit K observe T
  let c : ℝ := (∑ i, θ i ^ 2) / 2
  let β (y : Row n) (i : Fin n) := appendixLampertiDrift D rate x y i
  let h (y : Row n) := ∑ i, θ i * β y i
  have hx := hKch hxK
  let : IsProbabilityMeasure Q := hD.appendixConditioned_probability hAO rate horder hr x hx
  have hβ (i : Fin n) : ContinuousOn (fun y => β y i) (orderedIn D.interval n) :=
    hD.appendixLampertiDrift_continuousOn hI he rate x horder hr hx i
  have hh : ContinuousOn h K := continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ((hβ i).mono hKch)
  obtain ⟨F,hF,⟨C,hC⟩,hFE⟩ := appendix_exists_bounded_continuous_extension K hK h hh
  obtain ⟨f,hf,hfn,hfg⟩ := hD.exists_appendix_lampertiExponential_localizations x θ l u hx hlu hseg
  let A (t : Time) (w : EnsemblePath n) : ℂ := -(c : ℂ) + (F (observe t w) : ℂ) * Complex.I
  let Z (t : Time) (w : EnsemblePath n) : ℂ := ∏ i, f i (observe t w i)
  have hAc (w : EnsemblePath n) : Continuous (fun t => A t w) :=
    continuous_const.add ((Complex.continuous_ofReal.comp (hF.comp
      (continuous_pi (fun i => (w i).property)))).mul continuous_const)
  have hAa : StronglyAdapted (appendixObservationFiltration n) A := by
    intro t
    exact stronglyMeasurable_const.add ((Complex.continuous_ofReal.comp hF).comp_stronglyMeasurable
      (measurable_observe_naturalPast le_rfl).stronglyMeasurable |>.mul stronglyMeasurable_const)
  have hZc (w : EnsemblePath n) : Continuous (fun t => Z t w) :=
    continuous_finsetProd _ fun i _ => (hf i).continuous.comp (w i).property
  have hZa : StronglyAdapted (appendixObservationFiltration n) Z := by
    intro t
    exact (continuous_finsetProd Finset.univ (fun i _ => (hf i).continuous.comp (continuous_apply i)))
      |>.comp_stronglyMeasurable (measurable_observe_naturalPast le_rfl).stronglyMeasurable
  have hAb (t : Time) (w : EnsemblePath n) : ‖A t w‖ ≤ |c| + C := by
    apply (norm_add_le _ _).trans
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one] using
      add_le_add_right (hC (observe t w)) |c|
  have hZb (t : Time) (w : EnsemblePath n) : ‖Z t w‖ ≤ 1 := by
    simp [Z,norm_prod,hfn]
  have hStop := appendixCompactExit_isStoppingTime K T
  have hqm : Measurable q := by
    have ht := (hStop.measurable_of_le (fun w => WithTop.coe_le_coe.mpr
      (appendixCompactExit_le K observe T w))).untopA
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using
      ht.mono ((appendixObservationFiltration n).le T) le_rfl
  have hstart : ∀ᵐ w ∂Q, observe 0 w = x :=
    (independentLaw_ae_start hD hr hx.1).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le
  have hgen {s : Time} {w : EnsemblePath n} (hy : observe s w ∈ K) :
      appendixComplexSingularTensorGenerator D rate f (observe s w) = A s w * Z s w := by
    rw [hD.appendix_lampertiTensor_generator rate x θ (observe s w) hx (hKch hy) f
      (fun i => hfg i _ (hKbox _ hy i))]
    simp only [A,Z,hFE hy,c,h,β]
  obtain ⟨M,hM,_,hME⟩ := hD.exists_appendixConditioned_stopped_complex_tensor_martingale hAO rate horder hr
    x l u hlu hseg K hK hxK hKbox hKreg hKch f hf T
  let AZ (t : Time) (w : EnsemblePath n) := A t w * Z t w
  have hAZc (w : EnsemblePath n) : Continuous (fun t => AZ t w) := (hAc w).mul (hZc w)
  have hAZa : StronglyAdapted (appendixObservationFiltration n) AZ :=
    fun t => (hAa t).mul (hZa t)
  have hAzPrim := appendix_minClock_adapted q hStop
    (appendixTimePrimitive_adapted AZ (hAZa.isStronglyProgressive_of_continuous hAZc))
    (appendixTimePrimitive_continuous AZ hAZc)
  have hM' : Martingale (fun t w => Z (min t (q w)) w -
      appendixTimePrimitive AZ (min t (q w)) w) (appendixObservationFiltration n) Q := by
    apply (hM.add (martingale_const (appendixObservationFiltration n) Q (∏ i, f i (x i)))).congr
      ((appendix_minClock_adapted q hStop hZa hZc).sub hAzPrim)
    intro t
    filter_upwards [hME,hstart] with w hw h0
    have hStay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (h0 ▸ hxK)
    have hInt : (∫ z in (0 : ℝ)..((min t (q w) : Time) : ℝ),
        appendixComplexSingularTensorGenerator D rate f (observe z.toNNReal w)) =
        appendixTimePrimitive AZ (min t (q w)) w := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (min t (q w)).coe_nonneg] at hz
      apply hgen
      exact hStay _ (((Real.toNNReal_le_iff_le_coe).mpr hz.2).trans (min_le_right _ _))
    change M t w + (∏ i, f i (x i)) = _
    rw [hw t,hInt]
    change Z (min t (q w)) w - _ - _ + _ = _
    simp only [Pi.sub_apply]
    ring
  have hExp := appendix_stopped_exponential_integrating_factor q hqm hStop T
    (appendixCompactExit_le K observe T) A Z hAa hZa hAc hZc (|c|+C) 1 hAb hZb hM'
  refine ⟨_,hExp,?_⟩
  filter_upwards [hstart] with w h0 t
  let r := min t (q w)
  have hStay := appendixCompactExit_prefix K hK.isClosed observe T w
    (continuous_pi (fun i => (w i).property)) (h0 ▸ hxK)
  have hy : observe r w ∈ K := hStay _ (min_le_right _ _)
  have hZeq := appendix_lampertiTensor_value x θ (observe r w) f (fun i => hfg i _ (hKbox _ hy i))
  have hChart (z : ℝ) (hz : z ∈ uIcc (0 : ℝ) (r : ℝ)) : observe z.toNNReal w ∈ K := by
    rw [uIcc_of_le r.coe_nonneg] at hz
    exact hStay _ (((Real.toNNReal_le_iff_le_coe).mpr hz.2).trans (min_le_right _ _))
  let g (z : ℝ) := F (observe z.toNNReal w)
  have hg : Continuous g := hF.comp ((continuous_pi (fun i => (w i).property)).comp continuous_real_toNNReal)
  let b (i : Fin n) (z : ℝ) := β (appendixSafeRow D x (observe z.toNNReal w)) i
  have hbi (i : Fin n) : IntervalIntegrable (b i) volume 0 (r : ℝ) := by
    have ho : Continuous (fun z : ℝ => observe z.toNNReal w) :=
      (continuous_pi (fun i => (w i).property)).comp continuous_real_toNNReal
    apply ((hβ i).comp ho.continuousOn (fun z hz => hKch (hChart z hz))).intervalIntegrable.congr
    intro z hz
    change β (observe z.toNNReal w) i = b i z
    rw [show b i z = β (appendixSafeRow D x (observe z.toNNReal w)) i by rfl,
      appendixSafeRow_eq_of_mem (hKch (hChart z (uIoc_subset_uIcc hz)))]
  have hgb : (∫ z in (0 : ℝ)..(r : ℝ), g z) =
      ∑ i, θ i * (∫ z in (0 : ℝ)..(r : ℝ), b i z) := by
    calc
      _ = ∫ z in (0 : ℝ)..(r : ℝ), ∑ i, θ i * b i z := by
        apply intervalIntegral.integral_congr
        intro z hz
        have hKz := hChart z hz
        change F (observe z.toNNReal w) = ∑ i, θ i * β (appendixSafeRow D x (observe z.toNNReal w)) i
        rw [hFE hKz,appendixSafeRow_eq_of_mem (hKch hKz)]
      _ = ∑ i, ∫ z in (0 : ℝ)..(r : ℝ), θ i * b i z :=
        intervalIntegral.integral_finsetSum (fun i _ => (hbi i).const_mul _)
      _ = _ := by simp only [intervalIntegral.integral_const_mul]
  change Complex.exp (-(∫ z in (0 : ℝ)..(r : ℝ), -(c : ℂ) + (g z : ℂ) * Complex.I)) *
      (∏ i, f i (observe r w i)) = _
  rw [hZeq,appendix_primitive_exp_rate c _ g r (hg.intervalIntegrable _ _),hgb]
  unfold appendixBrownianSpectralProcess
  have hDiff : (∑ i, θ i * scalarLampertiPrimitive D.a (x i) (observe r w i)) -
      (∑ i, θ i * ∫ z in (0 : ℝ)..(r : ℝ), b i z) =
      ∑ i, θ i * appendixRecoveredBrownian D rate x i r w := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub]
    simp only [appendixRecoveredBrownian,appendixSafeRow_eq_of_mem (hKch hy),appendixTimePrimitive,b,β]
  rw [hDiff]
  have hc : c * (r : ℝ) = (∑ i, θ i ^ 2) * (r : ℝ) / 2 := by
    dsimp [c]
    ring
  rw [hc]

end MatrixBMDrift
