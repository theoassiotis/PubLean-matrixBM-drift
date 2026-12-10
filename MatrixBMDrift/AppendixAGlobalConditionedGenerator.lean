module
public import MatrixBMDrift.Section3Theorem
public import MatrixBMDrift.AppendixAGlobalBarrier
public import Mathlib.Probability.Martingale.Basic
public import InterlacingDiffusions.Stochastic.FiniteHorizonBayesMartingale

/-! # The actual finite-horizon survival likelihood for Appendix A

The likelihood is derived from the independent path restart law. No SDE law
identification is assumed. The weighted martingale transport below isolates the
remaining compact-test generator obligation explicitly.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The canonical observation filtration, with exactly the existing history sigma algebras. -/
def appendixObservationFiltration (n : ℕ) : Filtration Time
    (inferInstance : MeasurableSpace (EnsemblePath n)) where
  seq := naturalPast observe
  mono' := fun _ _ h => naturalPast_observe_mono h
  le' := naturalPast_observe_le

/-- The exact finite-horizon density of eternal-survival conditioning. -/
def appendixSurvivalLikelihood {n : ℕ} (K : Kernel (Row n) (EnsemblePath n))
    (I : Set ℝ) (P : Measure (EnsemblePath n)) (t : Time) : EnsemblePath n → ℝ≥0∞ :=
  (chamberSurvival I t).indicator
    (fun w => survivalProbability K I (observe t w) / P (noCollision I))

lemma measurable_appendixSurvivalLikelihood {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) {I : Set ℝ} (hI : IsOpen I)
    (P : Measure (EnsemblePath n)) (t : Time) :
    Measurable[naturalPast observe t] (appendixSurvivalLikelihood K I P t) :=
  (((measurable_survivalProbability K hI).comp (measurable_observe_naturalPast le_rfl)).div_const _).indicator
    (measurableSet_chamberSurvival_naturalPast hI t)

/-- On every event in the actual observation history, conditioning on eternal
survival is exactly multiplication by the restarted survival likelihood. -/
theorem HasDeterministicPathRestart.conditioned_history_likelihood {n : ℕ}
    {P : Measure (EnsemblePath n)} {K : Kernel (Row n) (EnsemblePath n)}
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (t : Time) {A : Set (EnsemblePath n)} (hA : MeasurableSet[naturalPast observe t] A) :
    ProbabilityTheory.cond P (noCollision I) A =
      ∫⁻ w in A, appendixSurvivalLikelihood K I P t w ∂P := by
  rw [ProbabilityTheory.cond_apply (measurableSet_noCollision hI),
    Set.inter_comm (noCollision I) A, hRestart.noCollision_event hI t hA]
  unfold appendixSurvivalLikelihood
  rw [lintegral_indicator (measurableSet_chamberSurvival hI t),
    Measure.restrict_restrict (measurableSet_chamberSurvival hI t)]
  simp only [ENNReal.div_eq_inv_mul]
  have hm : Measurable (fun w => survivalProbability K I (observe t w)) :=
    (measurable_survivalProbability K hI).comp (measurable_observe t)
  rw [lintegral_const_mul _ hm, Set.inter_comm (chamberSurvival I t) A]
  rfl

lemma appendixSurvivalLikelihood_lt_top {n : ℕ}
    (K : Kernel (Row n) (EnsemblePath n)) [IsMarkovKernel K]
    (I : Set ℝ) {P : Measure (EnsemblePath n)} (hp : P (noCollision I) ≠ 0)
    (t : Time) (w : EnsemblePath n) : appendixSurvivalLikelihood K I P t w < ⊤ := by
  classical
  by_cases hw : w ∈ chamberSurvival I t
  · simpa only [appendixSurvivalLikelihood, indicator_of_mem hw] using
      (show survivalProbability K I (observe t w) / P (noCollision I) < ⊤ from
        ENNReal.div_lt_top (measure_ne_top (K (observe t w)) _) hp)
  · simp only [appendixSurvivalLikelihood, indicator_of_notMem hw]
    exact ENNReal.zero_lt_top

/-- The real likelihood is integrable, with mean one, at every finite horizon. -/
theorem HasDeterministicPathRestart.survivalLikelihood_integrable {n : ℕ}
    {P : Measure (EnsemblePath n)} [IsProbabilityMeasure P]
    {K : Kernel (Row n) (EnsemblePath n)} [IsMarkovKernel K]
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (hp : P (noCollision I) ≠ 0) (t : Time) :
    Integrable (fun w => (appendixSurvivalLikelihood K I P t w).toReal) P ∧
      (∫ w, (appendixSurvivalLikelihood K I P t w).toReal ∂P) = 1 := by
  let := ProbabilityTheory.cond_isProbabilityMeasure hp
  have hm := (measurable_appendixSurvivalLikelihood K hI P t).mono (naturalPast_observe_le t) le_rfl
  have hmean : (∫⁻ w, appendixSurvivalLikelihood K I P t w ∂P) = 1 := by
    simpa only [setLIntegral_univ, measure_univ] using
      (hRestart.conditioned_history_likelihood hI t MeasurableSet.univ).symm
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hmean ▸ ENNReal.one_ne_top), ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_of_all _ (appendixSurvivalLikelihood_lt_top K I hp t)),
    hmean, ENNReal.toReal_one]

/-- The actual survival likelihood is a martingale under the unconditioned
path law, on the original canonical observation filtration. -/
theorem HasDeterministicPathRestart.survivalLikelihood_martingale {n : ℕ}
    {P : Measure (EnsemblePath n)} [IsProbabilityMeasure P]
    {K : Kernel (Row n) (EnsemblePath n)} [IsMarkovKernel K]
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (hp : P (noCollision I) ≠ 0) :
    Martingale (fun t w => (appendixSurvivalLikelihood K I P t w).toReal)
      (appendixObservationFiltration n) P := by
  let W := fun t w => (appendixSurvivalLikelihood K I P t w).toReal
  have hWa : StronglyAdapted (appendixObservationFiltration n) W := fun t =>
    (measurable_appendixSurvivalLikelihood K hI P t).ennreal_toReal.stronglyMeasurable
  have hWi (t) := (hRestart.survivalLikelihood_integrable hI hp t).1
  have he (t : Time) {A : Set (EnsemblePath n)} (hA : MeasurableSet[naturalPast observe t] A) :
      (∫ w in A, W t w ∂P) = (ProbabilityTheory.cond P (noCollision I)).real A := by
    rw [Measure.real, hRestart.conditioned_history_likelihood hI t hA]
    exact integral_toReal
      (((measurable_appendixSurvivalLikelihood K hI P t).mono (naturalPast_observe_le t) le_rfl).aemeasurable)
      (ae_of_all _ (appendixSurvivalLikelihood_lt_top K I hp t))
  refine ⟨hWa, fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (naturalPast_observe_le s) (hWi t)
    (fun _ _ _ => (hWi s).integrableOn) _ (hWa s).aestronglyMeasurable
  intro A hA _
  exact (he s hA).trans (he t (naturalPast_observe_mono hst A hA)).symm

/-- A history-measurable observable has its exact Doob weighted expectation
under the actual eternally conditioned path law. -/
theorem HasDeterministicPathRestart.conditioned_history_integral {n : ℕ}
    {P : Measure (EnsemblePath n)} [IsProbabilityMeasure P]
    {K : Kernel (Row n) (EnsemblePath n)} [IsMarkovKernel K]
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (hp : P (noCollision I) ≠ 0) (t : Time) (f : EnsemblePath n → ℝ)
    (hf : Measurable[naturalPast observe t] f) :
    (∫ w, f w ∂ProbabilityTheory.cond P (noCollision I)) =
      ∫ w, (appendixSurvivalLikelihood K I P t w).toReal * f w ∂P := by
  let Q := ProbabilityTheory.cond P (noCollision I)
  let R := P.withDensity (appendixSurvivalLikelihood K I P t)
  have hfm : Measurable f := hf.mono (naturalPast_observe_le t) le_rfl
  have heq : Q.map f = R.map f := by
    ext A hA
    rw [Measure.map_apply hfm hA, Measure.map_apply hfm hA,
      withDensity_apply _ (hfm hA)]
    exact hRestart.conditioned_history_likelihood hI t (hf hA)
  calc
    _ = ∫ z : ℝ, z ∂Q.map f := (integral_map hfm.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ z : ℝ, z ∂R.map f := by rw [heq]
    _ = ∫ w, f w ∂R := integral_map hfm.aemeasurable aestronglyMeasurable_id
    _ = _ := integral_withDensity_eq_integral_toReal_smul
      ((measurable_appendixSurvivalLikelihood K hI P t).mono (naturalPast_observe_le t) le_rfl)
      (ae_of_all _ (appendixSurvivalLikelihood_lt_top K I hp t)) f

/-- Integrability under eternal conditioning is exactly integrability of the
finite-history likelihood times the observable under the independent law. -/
theorem HasDeterministicPathRestart.conditioned_history_integrable_iff {n : ℕ}
    {P : Measure (EnsemblePath n)} [IsProbabilityMeasure P]
    {K : Kernel (Row n) (EnsemblePath n)} [IsMarkovKernel K]
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (hp : P (noCollision I) ≠ 0) (t : Time) (f : EnsemblePath n → ℝ)
    (hf : Measurable[naturalPast observe t] f) :
    Integrable f (ProbabilityTheory.cond P (noCollision I)) ↔
      Integrable (fun w => (appendixSurvivalLikelihood K I P t w).toReal * f w) P := by
  let Q := ProbabilityTheory.cond P (noCollision I)
  let R := P.withDensity (appendixSurvivalLikelihood K I P t)
  have hfm : Measurable f := hf.mono (naturalPast_observe_le t) le_rfl
  have heq : Q.map f = R.map f := by
    ext A hA
    rw [Measure.map_apply hfm hA, Measure.map_apply hfm hA,
      withDensity_apply _ (hfm hA)]
    exact hRestart.conditioned_history_likelihood hI t (hf hA)
  calc
    _ ↔ Integrable (fun z : ℝ => z) (Q.map f) :=
      (integrable_map_measure aestronglyMeasurable_id hfm.aemeasurable).symm
    _ ↔ Integrable (fun z : ℝ => z) (R.map f) := by rw [heq]
    _ ↔ Integrable f R := integrable_map_measure aestronglyMeasurable_id hfm.aemeasurable
    _ ↔ _ := by
      simpa only [smul_eq_mul] using integrable_withDensity_iff_integrable_smul'
        ((measurable_appendixSurvivalLikelihood K hI P t).mono (naturalPast_observe_le t) le_rfl)
        (ae_of_all _ (appendixSurvivalLikelihood_lt_top K I hp t)) (g := f)

/-- An explicit weighted martingale identity under the unconditioned path law
transports an adapted observable to the actual conditioned path law. -/
theorem HasDeterministicPathRestart.conditioned_martingale_of_weighted {n : ℕ}
    {P : Measure (EnsemblePath n)} [IsProbabilityMeasure P]
    {K : Kernel (Row n) (EnsemblePath n)} [IsMarkovKernel K]
    (hRestart : HasDeterministicPathRestart P K) {I : Set ℝ} (hI : IsOpen I)
    (hp : P (noCollision I) ≠ 0) (U : Time → EnsemblePath n → ℝ)
    (hU : StronglyAdapted (appendixObservationFiltration n) U)
    (hWU : Martingale (fun t w => (appendixSurvivalLikelihood K I P t w).toReal * U t w)
      (appendixObservationFiltration n) P) :
    Martingale U (appendixObservationFiltration n) (ProbabilityTheory.cond P (noCollision I)) := by
  let Q := ProbabilityTheory.cond P (noCollision I)
  let := ProbabilityTheory.cond_isProbabilityMeasure hp
  have hUi (t) : Integrable (U t) Q :=
    (hRestart.conditioned_history_integrable_iff hI hp t (U t) (hU t).measurable).mpr
      (hWU.integrable t)
  have he (t : Time) {A : Set (EnsemblePath n)} (hA : MeasurableSet[naturalPast observe t] A) :
      (∫ w in A, U t w ∂Q) = ∫ w in A, (appendixSurvivalLikelihood K I P t w).toReal * U t w ∂P := by
    have h := hRestart.conditioned_history_integral hI hp t (A.indicator (U t))
      ((hU t).measurable.indicator hA)
    rw [integral_indicator (naturalPast_observe_le t A hA)] at h
    calc
      _ = ∫ w, (appendixSurvivalLikelihood K I P t w).toReal * A.indicator (U t) w ∂P := h
      _ = _ := by
        rw [← integral_indicator (naturalPast_observe_le t A hA)]
        congr 1
        funext w
        by_cases hw : w ∈ A <;> simp [hw]
  refine ⟨hU, fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (naturalPast_observe_le s) (hUi t)
    (fun _ _ _ => (hUi s).integrableOn) _ (hU s).aestronglyMeasurable
  intro A hA _
  exact (he s hA).trans ((hWU.setIntegral_eq hst hA).trans
    (he t (naturalPast_observe_mono hst A hA)).symm)

/-- The literal determinant/product survival ratio in the paper's chamber. -/
def appendixPhysicalSurvivalLikelihood {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (t : Time) : EnsemblePath n → ℝ :=
  (chamberSurvival D.interval t).indicator
    (fun w => survivalQuotient D rate (observe t w) / survivalQuotient D rate x)

/-- Section 3 identifies every restarted survival probability with the literal
physical determinant/product ratio. -/
theorem DiffusionFamily.IsAdmissible.appendixSurvivalLikelihood_eq_physical
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (z : D.interval) (x : Row n) (hx : x ∈ orderedIn D.interval n) (t : Time) :
    appendixSurvivalLikelihood (independentPathKernel D hD rate hr z) D.interval
        (independentLaw (fun i => D.paths (rate i)) x) t =
      fun w => ENNReal.ofReal (appendixPhysicalSurvivalLikelihood D rate x t w) := by
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO horder hr
  have hs (y : Row n) (hy : y ∈ orderedIn D.interval n) := (hQ y hy).2.1
  have hp : 0 < survivalQuotient D rate x := div_pos (hQ x hx).1
    (Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hx.1 i)))
  funext w
  classical
  by_cases hw : w ∈ chamberSurvival D.interval t
  · have hy := hw t le_rfl
    simp only [appendixSurvivalLikelihood, appendixPhysicalSurvivalLikelihood, indicator_of_mem hw,
      survivalProbability, independentPathKernel_apply_of_interior D hD rate hr z hy.1,
      hs (observe t w) hy, hs x hx]
    exact (ENNReal.ofReal_div_of_pos hp).symm
  · simp only [appendixSurvivalLikelihood, appendixPhysicalSurvivalLikelihood,
      indicator_of_notMem hw, ENNReal.ofReal_zero]

/-- The literal physical likelihood is everywhere nonnegative, including
paths whose prefix has already left the chamber. -/
theorem DiffusionFamily.IsAdmissible.appendixPhysicalSurvivalLikelihood_nonneg
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ orderedIn D.interval n) (t : Time) (w : EnsemblePath n) :
    0 ≤ appendixPhysicalSurvivalLikelihood D rate x t w := by
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO horder hr
  have hp (y : Row n) (hy : y ∈ orderedIn D.interval n) : 0 < survivalQuotient D rate y :=
    div_pos (hQ y hy).1 (Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hy.1 i)))
  classical
  by_cases hw : w ∈ chamberSurvival D.interval t
  · simp only [appendixPhysicalSurvivalLikelihood, indicator_of_mem hw]
    exact div_nonneg (hp _ (hw t le_rfl)).le (hp x hx).le
  · simp only [appendixPhysicalSurvivalLikelihood, indicator_of_notMem hw, le_refl]

lemma DiffusionFamily.IsAdmissible.appendixSurvivalLikelihood_toReal_eq_physical
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (z : D.interval) (x : Row n) (hx : x ∈ orderedIn D.interval n) (t : Time) :
    (fun w => (appendixSurvivalLikelihood (independentPathKernel D hD rate hr z) D.interval
      (independentLaw (fun i => D.paths (rate i)) x) t w).toReal) =
      appendixPhysicalSurvivalLikelihood D rate x t := by
  rw [hD.appendixSurvivalLikelihood_eq_physical hAO rate horder hr z x hx t]
  exact funext (fun w => ENNReal.toReal_ofReal
    (hD.appendixPhysicalSurvivalLikelihood_nonneg hAO rate horder hr x hx t w))

/-- The paper's explicit survival gauge likelihood is a genuine martingale
under the actual independent scalar path law. -/
theorem DiffusionFamily.IsAdmissible.appendixPhysicalSurvivalLikelihood_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ orderedIn D.interval n) :
    Martingale (appendixPhysicalSurvivalLikelihood D rate x)
      (appendixObservationFiltration n) (independentLaw (fun i => D.paths (rate i)) x) := by
  obtain ⟨a,ha⟩ := hD.1.1
  let z : D.interval := ⟨a,ha⟩
  let P := independentLaw (fun i => D.paths (rate i)) x
  let K := independentPathKernel D hD rate hr z
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  have hRestart : HasDeterministicPathRestart P K := by
    dsimp only [P,K]
    rw [← independentPathKernel_apply_of_interior D hD rate hr z hx.1]
    exact independentPathKernel_hasRestart D hD rate hr z x
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO horder hr
  have hp : P (noCollision D.interval) ≠ 0 := by
    rw [(hQ x hx).2.1]
    exact (ENNReal.ofReal_pos.mpr (div_pos (hQ x hx).1
      (Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hx.1 i))))).ne'
  have he (t : Time) : (fun w => (appendixSurvivalLikelihood K D.interval P t w).toReal) =
      appendixPhysicalSurvivalLikelihood D rate x t :=
    hD.appendixSurvivalLikelihood_toReal_eq_physical hAO rate horder hr z x hx t
  convert hRestart.survivalLikelihood_martingale D.isOpen_interval hp using 1
  exact funext (fun t => (he t).symm)

/-- Exact finite-horizon path-history likelihood for the paper's literal gauge. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_history_likelihood
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ orderedIn D.interval n) (t : Time)
    {A : Set (EnsemblePath n)} (hA : MeasurableSet[naturalPast observe t] A) :
    ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval) A =
      ∫⁻ w in A, ENNReal.ofReal (appendixPhysicalSurvivalLikelihood D rate x t w)
        ∂independentLaw (fun i => D.paths (rate i)) x := by
  obtain ⟨a,ha⟩ := hD.1.1
  let z : D.interval := ⟨a,ha⟩
  have hRestart := independentPathKernel_hasRestart D hD rate hr z x
  rw [independentPathKernel_apply_of_interior D hD rate hr z hx.1] at hRestart
  rw [hRestart.conditioned_history_likelihood D.isOpen_interval t hA,
    hD.appendixSurvivalLikelihood_eq_physical hAO rate horder hr z x hx t]

/-- Exact expectation change for any observable measurable in a finite history. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_history_integral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ orderedIn D.interval n) (t : Time)
    (f : EnsemblePath n → ℝ) (hf : Measurable[naturalPast observe t] f) :
    (∫ w, f w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
      (noCollision D.interval)) =
      ∫ w, appendixPhysicalSurvivalLikelihood D rate x t w * f w
        ∂independentLaw (fun i => D.paths (rate i)) x := by
  obtain ⟨a,ha⟩ := hD.1.1
  let z : D.interval := ⟨a,ha⟩
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  have hRestart := independentPathKernel_hasRestart D hD rate hr z x
  rw [independentPathKernel_apply_of_interior D hD rate hr z hx.1] at hRestart
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO horder hr
  have hp : independentLaw (fun i => D.paths (rate i)) x (noCollision D.interval) ≠ 0 := by
    rw [(hQ x hx).2.1]
    exact (ENNReal.ofReal_pos.mpr (div_pos (hQ x hx).1
      (Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hx.1 i))))).ne'
  have h := hRestart.conditioned_history_integral D.isOpen_interval hp t f hf
  apply h.trans
  congr 1
  funext w
  rw [congrFun (hD.appendixSurvivalLikelihood_toReal_eq_physical hAO rate horder hr z x hx t) w]

/-- The explicit physical weighted-martingale prerequisite suffices for a
adapted test to be a martingale under the actual conditioned law.
For compensated generator tests, establishing this prerequisite from the scalar
martingale problems is the remaining stochastic generator-identification step. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_martingale_of_weighted
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ orderedIn D.interval n)
    (U : Time → EnsemblePath n → ℝ)
    (hU : StronglyAdapted (appendixObservationFiltration n) U)
    (hWU : Martingale (fun t w => appendixPhysicalSurvivalLikelihood D rate x t w * U t w)
      (appendixObservationFiltration n) (independentLaw (fun i => D.paths (rate i)) x)) :
    Martingale U (appendixObservationFiltration n)
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)) := by
  obtain ⟨a,ha⟩ := hD.1.1
  let z : D.interval := ⟨a,ha⟩
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  have hRestart := independentPathKernel_hasRestart D hD rate hr z x
  rw [independentPathKernel_apply_of_interior D hD rate hr z hx.1] at hRestart
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO horder hr
  have hp : independentLaw (fun i => D.paths (rate i)) x (noCollision D.interval) ≠ 0 := by
    rw [(hQ x hx).2.1]
    exact (ENNReal.ofReal_pos.mpr (div_pos (hQ x hx).1
      (Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hx.1 i))))).ne'
  apply hRestart.conditioned_martingale_of_weighted D.isOpen_interval hp U hU
  convert hWU using 1
  funext t w
  rw [congrFun (hD.appendixSurvivalLikelihood_toReal_eq_physical hAO rate horder hr z x hx t) w]

end MatrixBMDrift
