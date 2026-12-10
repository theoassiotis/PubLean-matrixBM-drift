module
public import MatrixBMDrift.AppendixBDeterminantalConditioned
/-! Fixed-start measurable density versions. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory Set ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal
namespace MatrixBMDrift.AppendixB
theorem measurable_intervalConditionedKernel_columns {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (t : Time) (hp : ∀ i, Measurable (D.p t (x i))) :
    Measurable (Function.uncurry (intervalConditionedKernel D rate x t)) := by
  classical
  let a : Fin n → ℝ → ℝ := fun j =>
    D.interval.indicator (D.eigenfunction (rate j))
  let b : Fin n → ℝ → ℝ := fun i => D.interval.indicator (D.p t (x i))
  have ha : ∀ j, Measurable (a j) := (eigenfunction_spectrallyControlled D rate hD hr).1
  have hb (i : Fin n) : Measurable (b i) :=
    (hp i).indicator D.isOpen_interval.measurableSet
  have heq (u v : ℝ) : intervalConditionedKernel D rate x t u v =
      ∑ j : Fin n, ∑ i : Fin n, Real.exp (-rate j * (t : ℝ)) * a j u *
        (initialPairingMatrix D.eigenfunction rate x)⁻¹ j i * b i v := by
    by_cases hu : u ∈ D.interval <;> by_cases hv : v ∈ D.interval <;>
      simp [intervalConditionedKernel, conditionedExtendedKernel, backwardColumn,
        forwardColumn, a, b, hu, hv]
  change Measurable (fun p : ℝ × ℝ => intervalConditionedKernel D rate x t p.1 p.2)
  simp_rw [heq]
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_const.mul ((ha j).comp measurable_fst)).mul_const _).mul
    ((hb i).comp measurable_snd)

theorem measurable_kernelDeterminant_intervalConditionedKernel_columns {n k : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (t : Time) (hp : ∀ i, Measurable (D.p t (x i))) :
    Measurable (fun y : Fin k → ℝ => kernelDeterminant (intervalConditionedKernel D rate x t) y) := by
  have hk := measurable_intervalConditionedKernel_columns D rate x hD hr t hp
  change Measurable (fun p : ℝ × ℝ => intervalConditionedKernel D rate x t p.1 p.2) at hk
  unfold kernelDeterminant
  have hd : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := continuous_id.matrix_det
  apply hd.measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  change Measurable (fun y : Fin k → ℝ => intervalConditionedKernel D rate x t (y i) (y j))
  have hc : Measurable (fun y : Fin k → ℝ => (y i, y j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  simpa only [Function.comp_def] using hk.comp hc

theorem rowFactorialMeasure_conditionedTransition_columns {k m : ℕ}
    (D : DiffusionFamily) (rate x : Row (k+m))
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (hx : ∀ i, x i ∈ D.interval) (hH : determinantH D.eigenfunction rate x ≠ 0)
    (t : Time) (ht : 0<t) (hp : ∀ i, Measurable (D.p t (x i)))
    (Q : Measure (Row (k+m)))
    (hQ : HasDensityOn Q volume (orderedIn D.interval (k+m))
      (generalConditionedDensity D.eigenfunction D.p rate t x)) :
    rowFactorialMeasure Q k =
      (Measure.pi (fun _ : Fin k => volume.restrict D.interval)).withDensity
        (fun y => ENNReal.ofReal
          (kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y)) := by
  have heq := conditionedDensity_eq_orderedProjectionEnsembleLaw D rate x t Q hQ
  rw [heq]
  have hdet (a : ℕ) := measurable_kernelDeterminant_intervalConditionedKernel_columns
    (k := a) D rate x hD hr t hp
  have hi (a : ℕ) : Integrable (fun y : Fin a → ℝ =>
      kernelDeterminant (intervalConditionedKernel D rate x t) y)
      (Measure.pi (fun _ => volume.restrict D.interval)) :=
    (integrable_conditionedExtendedKernel_equalTime D rate x hD hx hH t ht).congr
      (kernelDeterminant_intervalConditionedKernel_ae D rate x t).symm
  have hn : ∀ᵐ y ∂(Measure.pi (fun _ : Fin (k+m) => volume.restrict D.interval)).restrict
      (InterlacingDiffusions.strictChamber (k+m)),
      0 ≤ kernelDeterminant (intervalConditionedKernel D rate x t) y := by
    simp only [InterlacingDiffusions.strictChamber]
    rw [restrict_pi_orderedIn]
    have hpos := hQ.2.1
    filter_upwards [hpos, ae_restrict_mem (μ := (volume : Measure (Row (k+m))))
      (isOpen_orderedIn (n := k+m) D.isOpen_interval).measurableSet] with y hy hyI
    have hm : kernelDeterminant (intervalConditionedKernel D rate x t) y =
        generalConditionedDensity D.eigenfunction D.p rate t x y := by
      rw [← det_conditionedExtendedKernel_equalTime D rate x y t]
      unfold kernelDeterminant
      congr 1
      ext i j
      exact intervalConditionedKernel_eq D rate x t (hyI.1 i) (hyI.1 j)
    rwa [hm]
  rw [rowFactorialMeasure_orderedProjectionEnsembleLaw _ _
    (intervalConditionedKernel_projection D rate x hD hx hH t ht) hdet hi hn]
  exact withDensity_congr_ae ((kernelDeterminant_intervalConditionedKernel_ae D rate x t).fun_comp
    ENNReal.ofReal)

theorem rowFactorialMeasure_conditionedTransition_all_columns {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (hx : ∀ i, x i ∈ D.interval) (hH : determinantH D.eigenfunction rate x ≠ 0)
    (t : Time) (ht : 0<t) (hp : ∀ i, Measurable (D.p t (x i)))
    (Q : Measure (Row n))
    (hQ : HasDensityOn Q volume (orderedIn D.interval n)
      (generalConditionedDensity D.eigenfunction D.p rate t x)) (k : ℕ) :
    rowFactorialMeasure Q k =
      (Measure.pi (fun _ : Fin k => volume.restrict D.interval)).withDensity
        (fun y => ENNReal.ofReal
          (kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y)) := by
  by_cases hkn : k≤n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact rowFactorialMeasure_conditionedTransition_columns D rate x hD hr hx hH t ht hp Q hQ
  · rw [rowFactorialMeasure_eq_zero_of_lt Q (by omega)]
    have hz (y : Fin k → ℝ) :
        kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y = 0 := by
      simp_rw [conditionedExtendedKernel_equalTime_eq_sum_dual]
      exact kernelDeterminant_finiteRank_eq_zero (by omega) _ _ y
    simp_rw [hz]
    simp

/-- Admissibility at rate zero makes every positive-time scalar transition
section measurable almost everywhere, for the literal supplied density. -/
theorem scalar_transition_aemeasurable (D : DiffusionFamily) (hD : D.IsAdmissible)
    {u : ℝ} (hu : u ∈ D.interval) {t : Time} (ht : 0<t) :
    AEMeasurable (D.p t u) (volume.restrict D.interval) := by
  have h0 := hD.2 0 le_rfl
  obtain ⟨c, hc, hφ⟩ := h0.1 rfl
  have hq := ((h0.2.2.2 u hu).2.2.2 t ht).1
  apply hq.congr
  filter_upwards [ae_restrict_mem (μ := volume) D.isOpen_interval.measurableSet] with v hv
  simp [hφ u hu, hφ v hv, ne_of_gt hc]

/-- A Borel representative of each actual positive-time interior section. -/
def scalarBorelVersion (D : DiffusionFamily) (hD : D.IsAdmissible) (t : Time) (u : ℝ) : ℝ → ℝ := by
  classical
  exact if h : 0<t ∧ u ∈ D.interval then
    AEMeasurable.mk (D.p t u) (scalar_transition_aemeasurable D hD h.2 h.1)
  else D.p t u

theorem scalarBorelVersion_measurable (D : DiffusionFamily) (hD : D.IsAdmissible)
    {u : ℝ} (hu : u ∈ D.interval) {t : Time} (ht : 0<t) :
    Measurable (scalarBorelVersion D hD t u) := by
  unfold scalarBorelVersion
  rw [dite_eq_left ⟨ht,hu⟩]
  exact AEMeasurable.measurable_mk _

theorem scalarBorelVersion_ae (D : DiffusionFamily) (hD : D.IsAdmissible)
    {u : ℝ} (hu : u ∈ D.interval) {t : Time} (ht : 0<t) :
    D.p t u =ᵐ[volume.restrict D.interval] scalarBorelVersion D hD t u := by
  unfold scalarBorelVersion
  rw [dite_eq_left ⟨ht,hu⟩]
  exact AEMeasurable.ae_eq_mk _

/-- Only the a.e density representative changes. All path laws, transition
measures, eigenfunctions and diffusion coefficients are literal source data. -/
def borelVersionFamily (D : DiffusionFamily) (hD : D.IsAdmissible) : DiffusionFamily :=
  { D with p := scalarBorelVersion D hD }

theorem borelVersionFamily_admissibleAt (D : DiffusionFamily) (hD : D.IsAdmissible)
    (rate0 : ℝ) (h : D.IsAdmissibleAt rate0) :
    (borelVersionFamily D hD).IsAdmissibleAt rate0 := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro u hu
  have hs := h.2.2.2 u hu
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro t ht
  apply (hs.2.2.2 t ht).congr_ae
  filter_upwards [scalarBorelVersion_ae D hD hu ht] with v hv
  change Real.exp (-rate0 * (t : ℝ)) * (D.eigenfunction rate0 v / D.eigenfunction rate0 u) *
      D.p t u v = Real.exp (-rate0 * (t : ℝ)) * (D.eigenfunction rate0 v / D.eigenfunction rate0 u) *
      scalarBorelVersion D hD t u v
  rw [hv]

theorem borelVersionFamily_admissible (D : DiffusionFamily) (hD : D.IsAdmissible) :
    (borelVersionFamily D hD).IsAdmissible :=
  ⟨hD.1, fun rate0 hr => borelVersionFamily_admissibleAt D hD rate0 (hD.2 rate0 hr)⟩

/-- Replacing scalar sections by Borel representatives preserves every
same-time correlation determinant almost everywhere on the literal reference. -/
theorem kernelDeterminant_borelVersionFamily_ae {n k : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (rate x : Row n)
    (hx : ∀ i, x i ∈ D.interval) (t : Time) (ht : 0<t) :
    (fun y : Fin k → ℝ => kernelDeterminant
      (fun u v => conditionedExtendedKernel (borelVersionFamily D hD) rate x t u t v) y) =ᵐ[
        Measure.pi (fun _ => volume.restrict D.interval)]
    (fun y => kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y) := by
  have hs : ∀ᵐ y : Fin k → ℝ ∂Measure.pi (fun _ => volume.restrict D.interval),
      ∀ i : Fin n, ∀ j : Fin k, D.p t (x i) (y j) = scalarBorelVersion D hD t (x i) (y j) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => volume.restrict D.interval)
        (i := j)).eventually (scalarBorelVersion_ae D hD (hx i) ht)))
  filter_upwards [hs] with y hy
  unfold kernelDeterminant
  congr 1
  ext a b
  simp only [borelVersionFamily, conditionedExtendedKernel, lt_self_iff_false, ite_false,
    neg_zero, zero_add, backwardColumn, forwardColumn, initialPairingMatrix]
  simp_rw [hy]

/-- All factorial correlations of a conditioned transition, independent of
any additional measurability condition on the supplied scalar density version. -/
theorem rowFactorialMeasure_conditionedTransition_of_admissible {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hr : ∀ j, 0 ≤ rate j) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0) (t : Time) (ht : 0<t)
    (Q : Measure (Row n))
    (hQ : HasDensityOn Q volume (orderedIn D.interval n)
      (generalConditionedDensity D.eigenfunction D.p rate t x)) (k : ℕ) :
    rowFactorialMeasure Q k =
      (Measure.pi (fun _ : Fin k => volume.restrict D.interval)).withDensity
        (fun y => ENNReal.ofReal
          (kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y)) := by
  let D' := borelVersionFamily D hD
  have hDa := borelVersionFamily_admissible D hD
  have hker (a : ℕ) := kernelDeterminant_borelVersionFamily_ae (k := a) D hD rate x hx t ht
  have hqae : (generalConditionedDensity D.eigenfunction D.p rate t x) =ᵐ[
      volume.restrict (orderedIn D.interval n)]
      (generalConditionedDensity D'.eigenfunction D'.p rate t x) := by
    have he := (hker n).restrict (s := InterlacingDiffusions.strictChamber n)
    simp only [InterlacingDiffusions.strictChamber] at he
    rw [restrict_pi_orderedIn] at he
    filter_upwards [he] with y hy
    rw [← det_conditionedExtendedKernel_equalTime D rate x y t,
      ← det_conditionedExtendedKernel_equalTime D' rate x y t]
    exact hy.symm
  have hDens := hQ.congr_ae hqae
  have hp (i : Fin n) : Measurable (D'.p t (x i)) :=
    scalarBorelVersion_measurable D hD (hx i) ht
  rw [rowFactorialMeasure_conditionedTransition_all_columns D' rate x
    (fun i => hDa.2 _ (hr i)) hr hx hH t ht hp Q hDens k]
  exact withDensity_congr_ae ((hker k).fun_comp ENNReal.ofReal)

/-- The source's literal conditioned independent diffusion has determinantal
factorial correlations of every order at each positive time. No density-version
measurability, Markov identification, or factorial-correlation premise remains. -/
theorem expectedFactorialMeasure_conditionedSingleTime_of_admissible {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (t : Time) (ht : 0<t) (k : ℕ) :
    expectedFactorialMeasure (conditionedSingleTimeConfigurationLaw D rate x t)
        ({(t : ℝ)} : Finset ℝ) k =
      ((Measure.pi (fun _ : Fin k => volume.restrict D.interval)).withDensity
        (fun y => ENNReal.ofReal
          (kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y))).map
            (singletonMark (t : ℝ)) := by
  obtain ⟨Q, hQ, hden⟩ := section3 n D rate hD hAO hstrict hr
  have h := hQ x hx
  have hinit : ∀ᵐ w ∂cond (independentLaw (fun i => D.paths (rate i)) x)
      (noCollision D.interval), observe 0 w = x :=
    (independentLaw_ae_start hD hr hx.1).filter_mono cond_absolutelyContinuous.ae_le
  have hd : HasDensityOn
      ((cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)).map (observe t))
      volume (orderedIn D.interval n) (generalConditionedDensity D.eigenfunction D.p rate t x) := by
    rw [h.2.2.map_eq_kernel hinit t]
    exact hden x hx t ht
  unfold conditionedSingleTimeConfigurationLaw
  rw [expectedFactorialMeasure_singleRow,
    rowFactorialMeasure_conditionedTransition_of_admissible D rate x hD hr hx.1
      (ne_of_gt h.1) t ht _ hd k]

end MatrixBMDrift.AppendixB
