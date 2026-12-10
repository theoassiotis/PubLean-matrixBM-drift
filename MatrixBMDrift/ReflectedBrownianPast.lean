module

public import MatrixBMDrift.ReflectedItoCompatibility
public import InterlacingDiffusions.Stochastic.IndependentTiltBrownian

/-! An upper-coordinate Brownian increment is independent of the common
raw vector past enlarged by the independent autonomous lower path and
upper initial point. This supplies the actual filtration for reflection. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal

namespace MatrixBMDrift

/-- A finite independent row of Brownian drivers retains the required
coordinate increment independence in the enlarged vector-history past. -/
theorem brownianRow_increment_indep_enlarged_past
    {Ω ι C : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : Time → Ω → ι → ℝ)
    (hW : ∀ t, Measurable (W t))
    (hB : ∀ i, IsBrownianReal (fun t ω => W t ω i) P)
    (hInd : iIndepFun (fun i ω t => W t ω i) P)
    (V : Ω → C) (hV : Measurable V)
    (hFresh : IndepFun V (fun ω i t => W t ω i) P)
    (i : ι) {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => W t ω i - W s ω i) inferInstance)
      (naturalPast W s ⊔ MeasurableSpace.comap V inferInstance) P := by
  classical
  let T := (Finset.univ : Finset ι).erase i
  let B (u : Time) (ω : Ω) := W u ω i
  let O (ω : Ω) (j : T) (u : Time) := W u ω j.val
  have hpaths (j : ι) : Measurable (fun ω u => W u ω j) :=
    Measurable.of_eval fun u => (measurable_pi_apply j).comp (hW u)
  have hBm : Measurable (fun ω u => B u ω) := hpaths i
  have hOm : Measurable O := Measurable.of_eval fun j => hpaths j.val
  have hSep : Disjoint ({i} : Finset ι) T := Finset.disjoint_singleton_left.mpr (by simp [T])
  have hBO : IndepFun (fun ω u => B u ω) O P := by
    exact (hInd.indepFun_finset {i} T hSep hpaths).comp
      (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ι))) measurable_id
  have hPair : IndepFun (fun ω => ((fun u => B u ω), O ω)) V P := by
    have hre : Measurable (fun z : ι → Time → ℝ => (z i, fun j : T => z j.val)) :=
      (measurable_pi_apply i).prodMk (Measurable.of_eval fun j => measurable_pi_apply j.val)
    exact hFresh.symm.comp hre measurable_id
  have hIndV : IndepFun (fun ω u => B u ω) (fun ω => (O ω, V ω)) P :=
    indepFun_pair_of_indep_blocks P _ _ _ hBm hOm hV hBO hPair
  let obs (ω : Ω) := ((fun u : Iic s => B u.val ω), (O ω, V ω))
  have hInc := brownian_increment_indep_joint_past P B (fun ω => (O ω, V ω))
    hBm (hB i) (hOm.prodMk hV) hIndV s t hst
  change Indep (MeasurableSpace.comap (fun ω => W t ω i - W s ω i) inferInstance)
    (MeasurableSpace.comap obs inferInstance) P at hInc
  apply indep_of_indep_of_le_right hInc
  refine sup_le ?_ (MeasurableSpace.comap_le_comap_of_eq_comp _ measurable_snd.snd rfl)
  apply iSup_le
  intro u
  let read (z : (Iic s → ℝ) × ((T → Time → ℝ) × C)) (j : ι) : ℝ :=
    if hj : j = i then z.1 u else z.2.1 ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ u.val
  have hRead : Measurable read := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · exact (show (fun z => read z j) = fun z => z.1 u by funext z; simp [read, hj]) ▸
        (measurable_pi_apply u).comp measurable_fst
    · exact (show (fun z => read z j) = fun z =>
          z.2.1 ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ u.val by
          funext z; simp [read, hj]) ▸
        (measurable_pi_apply u.val).comp ((measurable_pi_apply _).comp measurable_snd.fst)
  refine MeasurableSpace.comap_le_comap_of_eq_comp read hRead ?_
  funext ω j
  by_cases hj : j = i
  · subst j
    simp [read, obs, B]
  · simp [read, obs, O, hj]

end MatrixBMDrift
