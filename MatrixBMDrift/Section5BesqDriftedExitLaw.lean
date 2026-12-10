module

public import MatrixBMDrift.Section5BesqDriftedExitHorizon
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw

/-! Identification of the normalized finite-horizon gauge tilt with the
actual drifted transition family, at the level of complete path prefixes. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift
attribute [local instance] MarkovSemigroup.isMarkov

def besqDriftGaugeEigenvalue {n : ℕ} (μ : Row n) (t : Time) : ℝ≥0∞ :=
  (besqDriftDiscount μ t)⁻¹

theorem besqDriftDiscount_pos_finite {n : ℕ} (μ : Row n) (t : Time) :
    0 < besqDriftDiscount μ t ∧ besqDriftDiscount μ t < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _),ENNReal.ofReal_lt_top⟩

theorem besqDriftGaugeEigenvalue_pos_finite {n : ℕ} (μ : Row n) (t : Time) :
    0 < besqDriftGaugeEigenvalue μ t ∧ besqDriftGaugeEigenvalue μ t < ∞ := by
  exact ⟨ENNReal.inv_pos.mpr (besqDriftDiscount_pos_finite μ t).2.ne,
    ENNReal.inv_lt_top.mpr (besqDriftDiscount_pos_finite μ t).1⟩

theorem besqDriftGaugeEigenvalue_zero {n : ℕ} (μ : Row n) : besqDriftGaugeEigenvalue μ 0 = 1 := by
  simp [besqDriftGaugeEigenvalue]

theorem besqDriftGaugeEigenvalue_add {n : ℕ} (μ : Row n) (s t : Time) :
    besqDriftGaugeEigenvalue μ (s+t) = besqDriftGaugeEigenvalue μ t * besqDriftGaugeEigenvalue μ s := by
  simp only [besqDriftGaugeEigenvalue,besqDriftDiscount_add]
  rw [ENNReal.mul_inv (Or.inl (besqDriftDiscount_pos_finite μ s).1.ne')
    (Or.inl (besqDriftDiscount_pos_finite μ s).2.ne),mul_comm]

theorem besqDriftGauge_central_eigen {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : BesqKilledPathSource (Ω := Ω) n ν x) (t : Time) (z : Chamber n) :
    (∫⁻ y, besqDriftGaugeWeight ν μ.val y ∂(S.doobSemigroup hν).kernel t z) =
      besqDriftGaugeEigenvalue μ.val t * besqDriftGaugeWeight ν μ.val z := by
  have he := (besqDriftGaugeEigenData_of_source hν μ hμ S).eigen 0 t bot_le z
  change besqDriftDiscount μ.val (t-0) *
    (∫⁻ y, besqDriftGaugeWeight ν μ.val y ∂(S.doobSemigroup hν).kernel (t-0) z) = _ at he
  simp only [tsub_zero] at he
  calc
    _ = ((besqDriftDiscount μ.val t)⁻¹ * besqDriftDiscount μ.val t) *
        (∫⁻ y, besqDriftGaugeWeight ν μ.val y ∂(S.doobSemigroup hν).kernel t z) := by
      rw [ENNReal.inv_mul_cancel (besqDriftDiscount_pos_finite μ.val t).1.ne'
        (besqDriftDiscount_pos_finite μ.val t).2.ne,one_mul]
    _ = _ := by rw [mul_assoc,he]; rfl

/-- The exact drift-gauge transform of an actual central BESQ semigroup. -/
def besqDriftCentralTransform {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : BesqKilledPathSource (Ω := Ω) n ν x) : MarkovSemigroup (Chamber n) := by
  have H := hTransform_semigroup (S.doobSemigroup hν).kernel (besqDriftGaugeEigenvalue μ.val)
    (continuous_besqDriftGaugeWeight hν μ.val hμ).measurable
    (besqDriftGaugeWeight_pos_finite hν μ hμ) (besqDriftGaugeEigenvalue_pos_finite μ.val)
    (besqDriftGaugeEigenvalue_zero μ.val) (besqDriftGaugeEigenvalue_add μ.val)
    (S.doobSemigroup hν).zero (S.doobSemigroup hν).add (besqDriftGauge_central_eigen hν μ hμ S)
  exact ⟨fun t => hTransform ((S.doobSemigroup hν).kernel t) (besqDriftGaugeEigenvalue μ.val t)
    (besqDriftGaugeWeight ν μ.val),H.2.1,H.1,H.2.2⟩

/-- At positive times the constructed transform is the literal weighted
central kernel already identified with the actual drifted spectral density. -/
theorem besqDriftCentralTransform_kernel_pos {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : BesqKilledPathSource (Ω := Ω) n ν x) (t : Time) (ht : 0 < t) :
    (besqDriftCentralTransform hν μ hμ S).kernel t = besqDriftWeightedKernel hν μ.val t ht := by
  dsimp [besqDriftCentralTransform,hTransform,besqDriftGaugeEigenvalue,besqDriftWeightedKernel]
  simp only [S.doobSemigroup_kernel_pos hν t ht,inv_inv]

private def evalHistory {n : ℕ} : Filtration Time (inferInstance : MeasurableSpace C(Time,Chamber n)) :=
  ⟨naturalPast (fun t p => p t),by
    intro s t hst
    apply iSup_le
    intro u
    exact le_iSup_of_le ⟨u.val,u.property.trans hst⟩ le_rfl,
    naturalPast_le _ (fun t => ContinuousMap.measurable_eval t)⟩

/-- The exact terminal gauge tilt has the drifted stopped finite-dimensional
laws. The source process, the original initial row, and the transformed kernel
are fixed; no finite-law or path identification premise is added. -/
theorem besqDriftHorizon_finite_laws {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : BesqKilledPathSource (Ω := Ω) n ν x)
    (P : Measure C(Time,Chamber n))
    (hP : HasMarkovLaw P (fun t p => p t) (S.doobSemigroup hν))
    (hstart : ∀ᵐ p ∂P, p 0 = x) (T : Time) :
    HasMarkovFiniteDimensionalLaws (besqDriftHorizonMeasure P ν μ.val T)
      (fun t p => p (min t T)) (Measure.dirac x)
      (MarkovTransitionFamily.ofStoppedSemigroup
        (besqDriftCentralTransform hν μ hμ S).kernel
        (besqDriftCentralTransform hν μ hμ S).isMarkov
        (besqDriftCentralTransform hν μ hμ S).zero
        (besqDriftCentralTransform hν μ hμ S).add T) := by
  let Z (t : Time) (p : C(Time,Chamber n)) := (p t).val
  let τ (_p : C(Time,Chamber n)) : WithTop Time := ⊤
  have hLive (t : Time) : liveCarrierPath x Z (t:ℝ) = fun p => p t := by
    funext p
    apply Subtype.ext
    simpa only [Real.toNNReal_coe] using liveCarrierPath_coe_of_mem x Z (t:ℝ) p
      (by simpa only [Z,Real.toNNReal_coe] using (p t).property)
  have hKilled (M : Measure C(Time,Chamber n)) (t : Time) :
      nnrealKilledCarrierMeasure M x Z τ t = M.map (fun p => p t) := by
    simp only [nnrealKilledCarrierMeasure,τ,WithTop.coe_lt_top,Set.ofPred_true,
      Measure.restrict_univ,hLive]
  have hInit : nnrealKilledCarrierMeasure P x Z τ 0 = Measure.dirac x := by
    change nnrealKilledCarrierMeasure P x Z τ ((0:Time):ℝ) = _
    rw [hKilled,Measure.map_congr hstart,Measure.map_const]
    haveI := hP.1
    rw [measure_univ,one_smul]
  have hF := nnrealKilledDoobMeasure_finite_laws P x Z τ (evalHistory (n := n))
    (fun _ => by simp only [τ,WithTop.coe_lt_top,Set.ofPred_true,MeasurableSet.univ])
    (fun t => by
      rw [hLive]
      change Measurable[naturalPast (fun u (p : C(Time,Chamber n)) => p u) t] (fun p => p t)
      exact measurable_naturalPast (fun u (p : C(Time,Chamber n)) => p u) le_rfl)
    (S.doobSemigroup hν).kernel (S.doobSemigroup hν).zero (S.doobSemigroup hν).add
    (besqDriftGaugeWeight ν μ.val) (continuous_besqDriftGaugeWeight hν μ.val hμ).measurable
    (besqDriftGaugeWeight_pos_finite hν μ hμ) (besqDriftGaugeEigenvalue μ.val)
    (besqDriftGaugeEigenvalue_zero μ.val) (besqDriftGaugeEigenvalue_pos_finite μ.val)
    (besqDriftGaugeEigenvalue_add μ.val) (besqDriftGauge_central_eigen hν μ hμ S)
    (fun s t hst A hA => by
      rw [hKilled,hKilled]
      exact hP.restrict_map_eq_bind hst.le A hA) hInit T
  have hMeasure : nnrealKilledDoobMeasure P x Z τ (besqDriftGaugeWeight ν μ.val)
      (besqDriftGaugeEigenvalue μ.val) T = besqDriftHorizonMeasure P ν μ.val T := by
    unfold nnrealKilledDoobMeasure besqDriftHorizonMeasure processDoobMeasure
    apply withDensity_congr_ae
    filter_upwards [hstart] with p hp
    simp only [τ,WithTop.coe_lt_top,Set.ofPred_true,indicator_univ,hLive,
      besqDriftGaugeEigenvalue,inv_inv,processDoobDensity,hp]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hObs : (fun t => liveCarrierPath x Z (min t T : Time)) = fun t p => p (min t T) := by
    funext t
    exact hLive (min t T)
  rw [hMeasure,hObs] at hF
  exact hF.2

/-- Clamp a continuous ambient row path at a deterministic horizon. -/
def besqDriftClampRow {n : ℕ} (T : Time) (p : C(Time,Row n)) : C(Time,Row n) :=
  ⟨fun t => p (min t T),p.continuous.comp (continuous_id.min continuous_const)⟩

/-- Include and clamp a strict chamber path in ambient row coordinates. -/
def besqDriftClampChamber {n : ℕ} (T : Time) (p : C(Time,Chamber n)) : C(Time,Row n) :=
  ⟨fun t => (p (min t T)).val,
    continuous_subtype_val.comp (p.continuous.comp (continuous_id.min continuous_const))⟩

theorem measurable_besqDriftClampRow {n : ℕ} (T : Time) :
    Measurable (besqDriftClampRow (n := n) T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (min t T)

theorem measurable_besqDriftClampChamber {n : ℕ} (T : Time) :
    Measurable (besqDriftClampChamber (n := n) T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_subtype_coe.comp (ContinuousMap.measurable_eval (min t T))

/-- The actual strict drifted Markov path, through any finite horizon, is
exactly the normalized terminal-gauge tilt of the actual central path law.
The conclusion is equality of complete Borel path-prefix laws, not just
one-time marginals. The central law and its actual killed BESQ source remain
explicit so that their provenance cannot be confused with a density premise. -/
theorem besqDrift_path_prefix_eq_horizonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : BesqKilledPathSource (Ω := Ω) n ν x)
    (P : Measure C(Time,Chamber n))
    (hP : HasMarkovLaw P (fun t p => p t) (S.doobSemigroup hν))
    (hPstart : ∀ᵐ p ∂P, p 0 = x)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν μ.val))
    (D : Measure C(Time,Row n)) (hD : HasMarkovLaw D (fun t p => p t) Q)
    (hDstart : ∀ᵐ p ∂D, p 0 = x.val)
    (hSupport : ∀ t, ∀ᵐ p ∂D, p t ∈ positiveChamber n) (T : Time) :
    D.map (besqDriftClampRow T) =
      (besqDriftHorizonMeasure P ν μ.val T).map (besqDriftClampChamber T) := by
  let R := besqDriftCentralTransform hν μ hμ S
  have hKernel (t : Time) (z : Chamber n) :
      (Q.kernel t z.val).map (chamberReadout x) = R.kernel t z := by
    by_cases ht : t = 0
    · subst t
      rw [Q.zero,R.zero,Kernel.id_apply,Kernel.id_apply,
        Measure.map_dirac' (measurable_chamberReadout x),chamberReadout_coe]
    · have htp : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
      rw [besqDrift_kernel_eq_weighted_central hν μ hμ Q hQ t htp z,
        Measure.map_map (measurable_chamberReadout x) measurable_subtype_coe]
      have hid : chamberReadout x ∘ (Subtype.val : Chamber n → Row n) = id := by
        funext y
        exact chamberReadout_coe x y
      rw [hid,Measure.map_id]
      exact congrArg (fun K : Kernel (Chamber n) (Chamber n) => K z)
        (besqDriftCentralTransform_kernel_pos hν μ hμ S t htp).symm
  have hTyped := hD.map_chamberReadout x R hSupport hKernel
  have hDS : (fun p : C(Time,Row n) => chamberReadout x (p 0)) =ᵐ[D] fun _ => x :=
    hDstart.mono fun p hp => by
      change chamberReadout x (p 0) = x
      rw [hp,chamberReadout_coe]
  have hDF := hTyped.stopped_finite_laws T
  have hInitial : D.map (fun p => chamberReadout x (p 0)) = Measure.dirac x := by
    rw [Measure.map_congr hDS,Measure.map_const]
    haveI := hD.1
    rw [measure_univ,one_smul]
  rw [hInitial] at hDF
  have hPF := besqDriftHorizon_finite_laws hν μ hμ S P hP hPstart T
  let H := besqDriftHorizonMeasure P ν μ.val T
  let X (t : Time) (p : C(Time,Row n)) := chamberReadout x (p (min t T))
  let Y (t : Time) (p : C(Time,Chamber n)) := p (min t T)
  have hXm (t : Time) : StronglyMeasurable (X t) :=
    ((measurable_chamberReadout x).comp (ContinuousMap.measurable_eval _)).stronglyMeasurable
  have hYm (t : Time) : StronglyMeasurable (Y t) :=
    (ContinuousMap.measurable_eval _).stronglyMeasurable
  letI := hD.1
  letI := hP.1
  letI : IsProbabilityMeasure H :=
    (besqDriftHorizon_probability_and_consistency hν μ hμ S P hP).1 T
  let K := MarkovTransitionFamily.ofStoppedSemigroup R.kernel R.isMarkov R.zero R.add T
  have hDM : HasNaturalMarkovProperty D X hXm K :=
    hasNaturalMarkovProperty_of_markovFDD D (Measure.dirac x) K X hXm hDF
  have hPM : HasNaturalMarkovProperty H Y hYm K :=
    hasNaturalMarkovProperty_of_markovFDD H (Measure.dirac x) K Y hYm hPF
  apply ContinuousPathHorizon.map_continuousPath_eq_of_common_natural_markov
    (Function.Embedding.refl Time) D H (besqDriftClampRow T) (besqDriftClampChamber T)
    (measurable_besqDriftClampRow T) (measurable_besqDriftClampChamber T)
    X hXm Y hYm Subtype.val measurable_subtype_coe
    (fun t => (hSupport (min t T)).mono fun p hp => chamberReadout_coe_of_mem x hp)
    (fun _ => ae_of_all _ fun _ => rfl)
    (by exact hDF.initial.trans hPF.initial.symm) K hDM hPM

end MatrixBMDrift
