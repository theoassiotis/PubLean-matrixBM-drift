module

public import MatrixBMDrift.Section5BesqArrayRestartBase

/-! The recentered complete driver vector is fresh of the actual restarted
array state, on the original probability space and original shifted past. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open MatrixBougerol.CanonicalItoTimeShift
namespace MatrixBMDrift

/-- Full vector increment independence in the literal supplied array past. -/
theorem halfArrayDriverFiltration_vector_increment_indep_restart
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z)
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => W t ω-W s ω) inferInstance)
      (halfArrayDriverFiltration W Z hW hZ s) P := by
  let flat (t : Time) (ω : Ω) (i : Particle n) := W t ω i.1 i.2
  have hFlat (t : Time) : Measurable (flat t) := Measurable.of_eval fun j =>
    (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp (hW t))
  let reorder (f : Time → HalfArray n) (j : Particle n) (t : Time) := f t j.1 j.2
  have hReorder : Measurable reorder := Measurable.of_eval fun j => Measurable.of_eval fun t =>
    (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp (measurable_pi_apply t))
  have hind := brownianRow_vector_increment_indep_enlarged_past flat hFlat hB hInd Z hZ
    (hFresh.comp measurable_id hReorder) hst
  let unflat (v : Particle n → ℝ) (k : Level n) (i : Fin (rowWidth k)) := v ⟨k,i⟩
  have hUnflat : Measurable unflat := Measurable.of_eval fun k =>
    Measurable.of_eval fun i => measurable_pi_apply (⟨k,i⟩ : Particle n)
  apply indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hind (MeasurableSpace.comap_le_comap_of_eq_comp
      unflat hUnflat (show (fun ω => W t ω-W s ω) =
        unflat ∘ (fun ω i => flat t ω i-flat s ω i) from rfl)))
  change naturalPast W s ⊔ MeasurableSpace.comap Z inferInstance ≤
    naturalPast flat s ⊔ MeasurableSpace.comap Z inferInstance
  refine sup_le_sup_right ?_ _
  apply iSup_le
  intro u
  exact (MeasurableSpace.comap_le_comap_of_eq_comp unflat hUnflat
    (show W u.val = unflat ∘ flat u.val from rfl)).trans
    (le_iSup (fun r : Iic s => MeasurableSpace.comap (flat r.val) inferInstance) u)

/-- The actual future driver blocks are Brownian and mutually independent,
and the entire future path vector is independent of the actual state X(s). -/
theorem IsReflectedHalfArray.deterministicRestart_driver_inputs
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (s : Time) :
    Measurable (X s) ∧ (∀ t, Measurable (besqArrayRestartDriver W s t)) ∧
      (∀ j : Particle n, IsBrownianReal (fun t ω => besqArrayRestartDriver W s t ω j.1 j.2) P) ∧
      iIndepFun (fun j : Particle n => fun ω t => besqArrayRestartDriver W s t ω j.1 j.2) P ∧
      IndepFun (X s) (fun ω t => besqArrayRestartDriver W s t ω) P := by
  letI : IsProbabilityMeasure P := hRef.1
  obtain ⟨_,hW,hZ,hB,hInd,hFresh,hAdapt,_,_⟩ := hRef
  let ℱ := halfArrayDriverFiltration W (X 0) hW hZ
  have hWa : StronglyAdapted ℱ W := by
    intro t
    exact ((measurable_naturalPast W le_rfl).mono
      (show naturalPast W t ≤ ℱ t from le_sup_left) le_rfl).stronglyMeasurable
  have hXa : Measurable[ℱ s] (X s) := (hAdapt s).1
  have hJoint := fun (u v : Time) (huv : u ≤ v) => halfArrayDriverFiltration_vector_increment_indep_restart
    W (X 0) hW hZ hB hInd hFresh huv
  have hFuture := brownianFuture_indep_const_of_adapted
    (fun t => (hWa t).measurable) hJoint s
  refine ⟨hXa.mono (ℱ.le s) le_rfl,fun t => (hW (s+t)).sub (hW s),
    fun j => shiftedBrownian_isBrownian (hB j) s,?_,?_⟩
  · exact hInd.comp (fun _ (f : Time → ℝ) t => f (s+t)-f s)
      (fun _ => Measurable.of_eval fun t => (measurable_pi_apply (s+t)).sub (measurable_pi_apply s))
  · change Indep (MeasurableSpace.comap (X s) inferInstance)
      (MeasurableSpace.comap (fun ω t => besqArrayRestartDriver W s t ω) inferInstance) P
    exact (indep_of_indep_of_le_right hFuture hXa.comap_le).symm

end MatrixBMDrift
