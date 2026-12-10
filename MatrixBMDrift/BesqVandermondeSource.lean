module

public import MatrixBMDrift.BesqVandermondeRestart
public import MatrixBMDrift.BesqInteriorConditioning
public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import MatrixBMDrift.BesqJointFeller

/-! Binding the Vandermonde comparison to the actual canonical independent
BESQ path family and its checked killed Karlin--McGregor law. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators
open InterlacingDiffusions

namespace MatrixBMDrift

/-- A measurable family of actual independent BESQ paths, with its proved
restart and killed determinant law. -/
structure BesqRestartReference (n : ℕ) (ν : ℝ) where
  paths : Kernel (Row n) (EnsemblePath n)
  markov : IsMarkovKernel paths
  restart : ∀ y, HasDeterministicPathRestart (paths y) paths
  start : ∀ y, ∀ᵐ w ∂paths y, observe 0 w = y
  positive : ∀ y : Chamber n, ∀ᵐ w ∂paths y.val, ∀ t, ∀ i, 0 < observe t w i
  killed_density : ∀ y : Chamber n, ∀ t : Time, 0 < t →
    HasDensityOn (((paths y.val).restrict (chamberSurvival (Ioi 0) t)).map (observe t))
      volume (positiveChamber n) (fun z => (Matrix.of fun i j => besqDensity ν t (y.val i) (z j)).det)

attribute [instance] BesqRestartReference.markov

def besqSourceHistory (n : ℕ) :
    Filtration Time (inferInstance : MeasurableSpace (EnsemblePath n)) :=
  ⟨naturalPast observe, fun _ _ h => naturalPast_observe_mono h, naturalPast_observe_le⟩

 
def besqSourceLifetime {n : ℕ} (w : EnsemblePath n) : WithTop Time :=
  ⨆ j : ℕ, (cappedCollisionTime observe ((j : Time) + 1) w : WithTop Time)

/- The clock and its closed-prefix identity are the receiving-space specialization
of pinned TwoRegularUpperClock.reflectedFirstCollisionTime and
lt_reflectedFirstCollisionTime_iff_of_continuous. -/
theorem besqSourceLifetime_iff {n : ℕ} (t : Time) (w : EnsemblePath n) :
    (t : WithTop Time) < besqSourceLifetime w ↔ w ∉ collisionEvent observe t := by
  rw [besqSourceLifetime, lt_iSup_iff]
  constructor
  · rintro ⟨j,hj⟩ ⟨u,hu,hColl⟩
    exact hColl (injective_before_cappedCollisionTime observe ((j : Time) + 1) w
      (hu.trans_lt (WithTop.coe_lt_coe.mp hj)))
  · intro hLive
    obtain ⟨j,hj⟩ := exists_nat_ge t
    refine ⟨j,WithTop.coe_lt_coe.mpr ?_⟩
    by_contra! h
    have ht : t < (j : Time) + 1 := hj.trans_lt (lt_add_one _)
    have hc := LaguerreGeneral.Internal.boundedClosedExitTime_touch
      (fun u w => collisionSensor (observe u w)) ((j : Time) + 1) w
      (continuous_collisionSensor.comp (continuous_observe w)) (h.trans_lt ht)
    exact hLive ⟨_,h,(collisionSensor_nonpos_iff _).mp hc⟩

theorem measurableSet_besqSource_alive (n : ℕ) (t : Time) :
    MeasurableSet {w : EnsemblePath n | (t : WithTop Time) < besqSourceLifetime w} := by
  have he : {w : EnsemblePath n | (t : WithTop Time) < besqSourceLifetime w} =
      (collisionEvent observe t)ᶜ := by ext w; exact besqSourceLifetime_iff t w
  rw [he]
  exact ((besqSourceHistory n).le t _
    (measurableSet_collisionEvent (besqSourceHistory n) observe
      (fun u => (measurable_observe_naturalPast le_rfl).stronglyMeasurable)
      continuous_observe t)).compl

theorem besqSource_alive_iff_survival {n : ℕ} (w : EnsemblePath n)
    (h0 : observe 0 w ∈ positiveChamber n) (hpos : ∀ t, ∀ i, 0 < observe t w i) (t : Time) :
    (t : WithTop Time) < besqSourceLifetime w ↔ w ∈ chamberSurvival (Ioi 0) t := by
  rw [besqSourceLifetime_iff]
  constructor
  · intro hn u hu
    refine ⟨hpos u, ?_⟩
    apply strictMono_of_no_collision (fun s => observe s w) (continuous_observe w) h0.2 u
    intro s hs
    by_contra hbad
    exact hn ⟨s, hs.trans hu, hbad⟩
  · intro hs ⟨u, hu, hbad⟩
    exact hbad (hs u hu).2.injective

theorem liveCarrierPath_observe_eq_readout {n : ℕ} (fallback : Chamber n) (t : Time) :
    liveCarrierPath fallback (observe (n := n)) t = chamberReadout fallback ∘ observe t := by
  funext w
  have ht : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  simp only [Function.comp_apply, chamberReadout, liveCarrierPath]
  rw [ht]

theorem adapted_besqSource_live {n : ℕ} (fallback : Chamber n) (t : Time) :
    Measurable[besqSourceHistory n t] (liveCarrierPath fallback (observe (n := n)) t) := by
  rw [liveCarrierPath_observe_eq_readout]
  exact (measurable_chamberReadout fallback).comp (measurable_observe_naturalPast le_rfl)

namespace BesqRestartReference

variable {n : ℕ} {ν : ℝ}

/-- The actual ambient collision-and-endpoint-killed transition. -/
def killed (R : BesqRestartReference n ν) (t : Time) : Kernel (Row n) (Row n) :=
  chamberKilledKernel R.paths (Ioi 0) t

instance killed_sfinite (R : BesqRestartReference n ν) (t : Time) : IsSFiniteKernel (R.killed t) := by
  unfold killed
  infer_instance

theorem killed_apply (R : BesqRestartReference n ν) (t : Time) (y : Row n) :
    R.killed t y = ((R.paths y).restrict (chamberSurvival (Ioi 0) t)).map (observe t) :=
  chamberKilledKernel_apply R.paths isOpen_Ioi t y

theorem killed_support (R : BesqRestartReference n ν) (t : Time) (y : Row n) :
    ∀ᵐ z ∂R.killed t y, z ∈ positiveChamber n := by
  rw [R.killed_apply]
  apply (ae_map_iff (measurable_observe t).aemeasurable
    (isOpen_orderedIn isOpen_Ioi).measurableSet).mpr
  filter_upwards [ae_restrict_mem (measurableSet_chamberSurvival isOpen_Ioi t)] with w hw
  exact hw t le_rfl

/-- The actual killed transition on the positive chamber subtype. -/
def chamberKilled (R : BesqRestartReference n ν) (fallback : Chamber n) (t : Time) :
    Kernel (Chamber n) (Chamber n) :=
  ((R.killed t).map (chamberReadout fallback)).comap Subtype.val measurable_subtype_coe

instance chamberKilled_sfinite (R : BesqRestartReference n ν) (fallback : Chamber n) (t : Time) :
    IsSFiniteKernel (R.chamberKilled fallback t) := by
  unfold chamberKilled
  infer_instance

theorem chamberKilled_apply (R : BesqRestartReference n ν) (fallback : Chamber n) (t : Time)
    (y : Chamber n) :
    R.chamberKilled fallback t y = (R.killed t y.val).map (chamberReadout fallback) := by
  rw [chamberKilled, Kernel.comap_apply, Kernel.map_apply _ (measurable_chamberReadout fallback)]

theorem chamberKilled_zero (R : BesqRestartReference n ν) (fallback : Chamber n) :
    R.chamberKilled fallback 0 = Kernel.id := by
  apply Kernel.ext
  intro y
  rw [R.chamberKilled_apply, R.killed_apply]
  have hs : ∀ᵐ w ∂R.paths y.val, w ∈ chamberSurvival (Ioi 0) 0 := by
    filter_upwards [R.start y.val] with w hw
    intro t ht
    have ht0 : t = 0 := le_antisymm ht bot_le
    subst t
    exact hw ▸ y.property
  rw [Measure.restrict_eq_self_of_ae_mem hs, Measure.map_congr (R.start y.val),
    Measure.map_const, measure_univ, one_smul, Measure.map_dirac' (measurable_chamberReadout fallback),
    chamberReadout_coe, Kernel.id_apply]

theorem chamberKilled_add (R : BesqRestartReference n ν) (fallback : Chamber n) (s t : Time) :
    R.chamberKilled fallback (s+t) = (R.chamberKilled fallback t).comp (R.chamberKilled fallback s) := by
  apply Kernel.ext
  intro y
  rw [R.chamberKilled_apply, show R.killed (s+t) = (R.killed t).comp (R.killed s) from
    chamberKilledKernel_add_of_pathRestart R.paths isOpen_Ioi R.restart s t,
    Kernel.comp_apply, Measure.map_bind (R.killed t).measurable.aemeasurable
      (measurable_chamberReadout fallback).aemeasurable,
    Kernel.comp_apply, R.chamberKilled_apply,
    Measure.bind_map (measurable_chamberReadout fallback).aemeasurable
      (R.chamberKilled fallback t).measurable.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [R.killed_support s y.val] with z hz
  rw [R.chamberKilled_apply, chamberReadout_coe_of_mem fallback hz]

/-- Inclusion of the subtype determinant kernel is its literal ambient density. -/
theorem besqKMPositive_map_eq_density {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (y : Chamber n) :
    (besqKMPositive n ν t y).map (Subtype.val : Chamber n → Row n) =
      densityOn volume (positiveChamber n)
        (fun z => (Matrix.of fun i j => besqDensity ν t (y.val i) (z j)).det) := by
  have hd : Continuous (fun z : Row n => (Matrix.of fun i j => besqDensity ν t (y.val i) (z j)).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_besqDensity hν t (y.val i)).comp (continuous_apply j)
  rw [besqKMPositive_apply n hν t y,
    map_withDensity_comp (positiveChamberVolume n) _ measurable_subtype_coe
      (fun z => ENNReal.ofReal ((Matrix.of fun i j => besqDensity ν t (y.val i) (z j)).det))
      hd.measurable.ennreal_ofReal, positiveChamberVolume_map]
  rfl

theorem chamberKilled_eq_besqKMPositive (R : BesqRestartReference n ν) (hν : 0 ≤ ν)
    (fallback : Chamber n) (t : Time) (ht : 0 < t) :
    R.chamberKilled fallback t = besqKMPositive n ν t := by
  apply Kernel.ext
  intro y
  rw [R.chamberKilled_apply, R.killed_apply, (R.killed_density y t ht).2.2,
    ← besqKMPositive_map_eq_density hν t y,
    Measure.map_map (measurable_chamberReadout fallback) measurable_subtype_coe]
  have hid : chamberReadout fallback ∘ (Subtype.val : Chamber n → Row n) = id := by
    funext z
    exact chamberReadout_coe fallback z
  rw [hid, Measure.map_id]

theorem map_bind_killed (R : BesqRestartReference n ν) (fallback : Chamber n)
    (t : Time) (μ : Measure (Row n)) (hμ : ∀ᵐ z ∂μ, z ∈ positiveChamber n) :
    (μ.bind (R.killed t)).map (chamberReadout fallback) =
      (μ.map (chamberReadout fallback)).bind (R.chamberKilled fallback t) := by
  rw [Measure.map_bind (R.killed t).measurable.aemeasurable (measurable_chamberReadout fallback).aemeasurable,
    Measure.bind_map (measurable_chamberReadout fallback).aemeasurable
      (R.chamberKilled fallback t).measurable.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [hμ] with z hz
  rw [R.chamberKilled_apply, chamberReadout_coe_of_mem fallback hz]

theorem liveKilled_eq_map (fallback : Chamber n) (P : Measure (EnsemblePath n))
    (hAlive : ∀ t : Time,
      {w | (t : WithTop Time) < besqSourceLifetime w} =ᵐ[P] chamberSurvival (Ioi 0) t)
    (A : Set (EnsemblePath n)) (t : Time) :
    nnrealKilledCarrierMeasure (P.restrict A) fallback observe besqSourceLifetime t =
      ((P.restrict (A ∩ chamberSurvival (Ioi 0) t)).map (observe t)).map (chamberReadout fallback) := by
  unfold nnrealKilledCarrierMeasure
  rw [Real.toNNReal_coe, liveCarrierPath_observe_eq_readout,
    Measure.restrict_congr_set (ae_restrict_of_ae (hAlive t)),
    Measure.restrict_restrict (measurableSet_chamberSurvival isOpen_Ioi t), inter_comm,
    Measure.map_map (measurable_chamberReadout fallback) (measurable_observe t)]

theorem conditional_live_killed (R : BesqRestartReference n ν) (fallback : Chamber n)
    (P : Measure (EnsemblePath n)) (hRestart : HasDeterministicPathRestart P R.paths)
    (hAlive : ∀ t : Time,
      {w | (t : WithTop Time) < besqSourceLifetime w} =ᵐ[P] chamberSurvival (Ioi 0) t)
    (s t : Time) (hst : s < t) (A : Set (EnsemblePath n))
    (hA : MeasurableSet[naturalPast observe s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) fallback observe besqSourceLifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) fallback observe besqSourceLifetime s).bind
        (R.chamberKilled fallback (t-s)) := by
  rw [liveKilled_eq_map fallback P hAlive A t, liveKilled_eq_map fallback P hAlive A s]
  have he := hRestart.killed_row_transition (I := Ioi (0 : ℝ)) isOpen_Ioi s (t-s) hA
  rw [add_tsub_cancel_of_le hst.le] at he
  rw [he]
  apply R.map_bind_killed
  apply (ae_map_iff (measurable_observe s).aemeasurable
    (isOpen_orderedIn isOpen_Ioi).measurableSet).mpr
  have hmA : MeasurableSet A := naturalPast_observe_le s _ hA
  filter_upwards [ae_restrict_mem (hmA.inter (measurableSet_chamberSurvival isOpen_Ioi s))] with w hw
  exact hw.2 s le_rfl

/-- Bind the exact random-start killed-source interface to a genuine path
law with the reference family's deterministic restart. -/
def randomSource (R : BesqRestartReference n ν) (hν : 0 ≤ ν) (fallback : Chamber n)
    (P : Measure (EnsemblePath n)) [IsProbabilityMeasure P]
    (hRestart : HasDeterministicPathRestart P R.paths)
    (hInitial : ∀ᵐ w ∂P, observe 0 w ∈ positiveChamber n)
    (hPositive : ∀ᵐ w ∂P, ∀ t, ∀ i, 0 < observe t w i) :
    BesqKilledRandomPathSource (Ω := EnsemblePath n) n ν fallback := by
  have hAlive (t : Time) : {w | (t : WithTop Time) < besqSourceLifetime w} =ᵐ[P]
      chamberSurvival (Ioi 0) t := by
    filter_upwards [hInitial, hPositive] with w h0 hp
    exact propext (besqSource_alive_iff_survival w h0 hp t)
  refine
    { measure := P
      probability := inferInstance
      process := observe
      measurable_process := measurable_observe
      continuous_process := ae_of_all _ continuous_observe
      lifetime := besqSourceLifetime
      measurable_alive := measurableSet_besqSource_alive n
      alive_zero := ?_
      before_exit := ?_
      history := besqSourceHistory n
      adapted_live := adapted_besqSource_live fallback
      kernel := R.chamberKilled fallback
      sfinite := fun _ => inferInstance
      zero := R.chamberKilled_zero fallback
      add := R.chamberKilled_add fallback
      density := R.chamberKilled_eq_besqKMPositive hν fallback
      conditional_killed := ?_ }
  · filter_upwards [hInitial, hPositive] with w h0 hp
    have hs : w ∈ chamberSurvival (Ioi 0) 0 := by
      intro t ht
      have ht0 : t = 0 := le_antisymm ht bot_le
      change observe t w ∈ positiveChamber n
      rw [ht0]
      exact h0
    simpa only [WithTop.coe_zero] using (besqSource_alive_iff_survival w h0 hp 0).mpr hs
  · filter_upwards [hInitial, hPositive] with w h0 hp
    intro t ht
    exact ((besqSource_alive_iff_survival w h0 hp t).mp ht) t le_rfl
  · intro s t hst A hA
    exact R.conditional_live_killed fallback P hRestart hAlive s t hst A hA

/-- The actual canonical path law for a deterministic interior start supplies
all fields of the killed BESQ source used by the support comparison. -/
def deterministicSource (R : BesqRestartReference n ν) (hν : 0 ≤ ν) (x : Chamber n) :
    BesqKilledPathSource (Ω := EnsemblePath n) n ν x := by
  have hInitial : ∀ᵐ w ∂R.paths x.val, observe 0 w ∈ positiveChamber n :=
    (R.start x.val).mono fun _ h0 => h0 ▸ x.property
  let V := R.randomSource hν x (R.paths x.val) (R.restart x.val) hInitial (R.positive x)
  exact
    { measure := V.measure
      probability := V.probability
      process := V.process
      measurable_process := V.measurable_process
      continuous_process := V.continuous_process
      lifetime := V.lifetime
      measurable_alive := V.measurable_alive
      before_exit := V.before_exit
      history := V.history
      adapted_live := V.adapted_live
      kernel := V.kernel
      sfinite := V.sfinite
      zero := V.zero
      add := V.add
      density := V.density
      conditional_killed := V.conditional_killed
      initial_killed := nnrealKilledCarrierMeasure_zero_eq_dirac
        (R.paths x.val) x observe besqSourceLifetime (R.start x.val) V.alive_zero }

/-- The checked independent canonical diffusion paths give this reference,
with the supplied joint-Feller hypothesis used only for killed KM. -/
def ofAdmissible (D : DiffusionFamily) (hD : D.IsAdmissible)
    (hI : D.interval = Ioi 0) (hp : D.p = besqDensity ν)
    (hFeller : D.BaseIndependentJointFeller n) : BesqRestartReference n ν := by
  let z : D.interval := ⟨1, by rw [hI]; norm_num⟩
  let K := independentPathKernel D hD (fun _ : Fin n => 0) (fun _ => le_rfl) z
  refine
    { paths := K
      markov := inferInstance
      restart := independentPathKernel_hasRestart D hD (fun _ => 0) (fun _ => le_rfl) z
      start := independentPathKernel_ae_start D hD (fun _ => 0) (fun _ => le_rfl) z
      positive := ?_
      killed_density := ?_ }
  · intro y
    have hy : ∀ i, y.val i ∈ D.interval := by simpa only [hI] using y.property.1
    rw [independentPathKernel_apply_of_interior D hD (fun _ => 0) (fun _ => le_rfl) z hy]
    exact (independentLaw_ae_mem_interval hD (rate := fun _ => 0) (fun _ => le_rfl) hy).mono
      (fun w hw t i => by
        change observe t w i ∈ Ioi (0 : ℝ)
        exact hI ▸ hw i t)
  · intro y t ht
    have hy : y.val ∈ orderedIn D.interval n := by
      simpa only [hI, positiveChamber] using y.property
    rw [independentPathKernel_apply_of_interior D hD (fun _ => 0) (fun _ => le_rfl) z hy.1]
    have hd := hD.base_killed_hasDensityOn hFeller y.val hy ht
    simpa only [hI, hp, positiveChamber] using hd

/-- Ordinary BESQ at every admissible real index has an actual canonical
independent-path reference; no stochastic input is left as a hypothesis. -/
theorem exists_reference (n : ℕ) (ν : ℝ) (hν : 0 ≤ ν) : Nonempty (BesqRestartReference n ν) := by
  have hδ : (2 : ℝ) ≤ 2*(ν+1) := by linarith
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily (2*(ν+1)) hδ
  have hindex : 2*(ν+1)/2-1 = ν := by ring
  rw [hindex] at hp hψ
  have hbase := (hD.2 0 le_rfl).base_kernel_eq_besq hν hI hp
  have hIclosed : D.interval ⊆ Ici 0 := by
    intro a ha
    exact (hI ▸ ha).le
  let E := D.withBesqFellerBase ν hν
  have hE : E.IsAdmissible := D.withBesqFellerBase_isAdmissible hν hIclosed
    (fun t a ha => hbase t ha) hD
  exact ⟨ofAdmissible E hE hI hp (D.withBesqFellerBase_baseIndependentJointFeller n hν)⟩

theorem restrict_paths_comp (R : BesqRestartReference n ν) (μ : Measure (Row n))
    (A : Set (EnsemblePath n)) (hA : MeasurableSet A) :
    (R.paths ∘ₘ μ).restrict A = (R.paths.restrict hA) ∘ₘ μ := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.bind_apply (hB.inter hA) R.paths.aemeasurable,
    Measure.bind_apply hB (R.paths.restrict hA).aemeasurable]
  apply lintegral_congr
  intro y
  rw [Kernel.restrict_apply, Measure.restrict_apply hB]

/-- Deterministic path restart is preserved by a measurable mixture of the
actual reference path family. -/
theorem restart_mixture (R : BesqRestartReference n ν) (μ : Measure (Row n)) :
    HasDeterministicPathRestart (R.paths ∘ₘ μ) R.paths := by
  intro s A hA
  have hmA : MeasurableSet A := naturalPast_observe_le s _ hA
  rw [R.restrict_paths_comp μ A hmA, Measure.map_comp _ _ (measurable_shiftEnsemble s),
    Measure.map_comp _ _ (measurable_observe s), Measure.comp_assoc]
  congr 1
  funext y
  rw [Kernel.map_apply _ (measurable_shiftEnsemble s), Kernel.restrict_apply,
    Kernel.comp_apply, Kernel.map_apply _ (measurable_observe s), Kernel.restrict_apply]
  exact R.restart y s A hA

/-- The reference family has the exact deterministic starting-state marginal. -/
theorem paths_map_zero (R : BesqRestartReference n ν) :
    R.paths.map (observe 0) = Kernel.id := by
  apply Kernel.ext
  intro y
  rw [Kernel.map_apply _ (measurable_observe 0), Measure.map_congr (R.start y),
    Measure.map_const, measure_univ, one_smul, Kernel.id_apply]

theorem mixture_map_zero (R : BesqRestartReference n ν) (μ : Measure (Row n)) :
    (R.paths ∘ₘ μ).map (observe 0) = μ := by
  rw [Measure.map_comp _ _ (measurable_observe 0), R.paths_map_zero, Measure.id_comp]



theorem measurableSet_positive_paths (n : ℕ) :
    MeasurableSet {w : EnsemblePath n | ∀ t, ∀ i, 0 < observe t w i} := by
  let O : Set (Row n) := {y | ∀ i, 0 < y i}
  have hO : IsOpen O := by
    have he : O = ⋂ i : Fin n, {y : Row n | 0 < y i} := by ext y; simp [O]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hm (k : ℕ) : MeasurableSet {w : EnsemblePath n | ∀ u : Iic (k : Time), observe u w ∈ O} := by
    let : Nonempty (Iic (k : Time)) := ⟨⟨0, show (0 : Time) ≤ k from bot_le⟩⟩
    have he : Icc (0 : Time) k = Iic (k : Time) := by ext u; exact ⟨And.right, fun h => ⟨bot_le,h⟩⟩
    let : CompactSpace (Iic (k : Time)) := isCompact_iff_compactSpace.mp (he ▸ isCompact_Icc)
    exact InterlacingDiffusions.Stochastic.measurableSet_forall_mem_open_of_continuous_paths
      (fun u : Iic (k : Time) => observe u) (fun u => measurable_observe u)
      (fun w => (continuous_observe w).comp continuous_subtype_val) hO
  have he : {w : EnsemblePath n | ∀ t, ∀ i, 0 < observe t w i} =
      ⋂ k : ℕ, {w : EnsemblePath n | ∀ u : Iic (k : Time), observe u w ∈ O} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h k u
      exact h u
    · intro h t
      obtain ⟨k,hk⟩ := exists_nat_ge t
      exact h k ⟨t,hk⟩
  rw [he]
  exact MeasurableSet.iInter hm

/-- The canonical measurable path mixture realizes any probability law on
interior starting spectra as a genuine random-start killed BESQ source. -/
def randomSourceForLaw (R : BesqRestartReference n ν) (hν : 0 ≤ ν) (fallback : Chamber n)
    (ρ : Measure (Chamber n)) [IsProbabilityMeasure ρ] :
    BesqKilledRandomPathSource (Ω := EnsemblePath n) n ν fallback := by
  let μ := ρ.map (Subtype.val : Chamber n → Row n)
  let P := R.paths ∘ₘ μ
  have hμ : ∀ᵐ y ∂μ, y ∈ positiveChamber n := by
    exact (ae_map_iff measurable_subtype_coe.aemeasurable
      (isOpen_orderedIn isOpen_Ioi).measurableSet).mpr (ae_of_all _ fun y => y.property)
  have hInitial : ∀ᵐ w ∂P, observe 0 w ∈ positiveChamber n := by
    apply Measure.ae_comp_of_ae_ae
      ((measurable_observe 0) (isOpen_orderedIn isOpen_Ioi).measurableSet)
    filter_upwards [hμ] with y hy
    exact (R.start y).mono fun _ h0 => h0 ▸ hy
  have hPos : ∀ᵐ w ∂P, ∀ t, ∀ i, 0 < observe t w i := by
    apply Measure.ae_comp_of_ae_ae (measurableSet_positive_paths n)
    filter_upwards [hμ] with y hy
    exact R.positive ⟨y,hy⟩
  exact R.randomSource hν fallback P (R.restart_mixture μ) hInitial hPos

/-- The random-start source has exactly the supplied initial spectral law. -/
theorem randomSourceForLaw_initial (R : BesqRestartReference n ν) (hν : 0 ≤ ν) (fallback : Chamber n)
    (ρ : Measure (Chamber n)) [IsProbabilityMeasure ρ] :
    let S := R.randomSourceForLaw hν fallback ρ
    S.measure.map (liveCarrierPath fallback S.process 0) = ρ := by
  change (R.paths ∘ₘ ρ.map (Subtype.val : Chamber n → Row n)).map
    (liveCarrierPath fallback observe 0) = ρ
  rw [show liveCarrierPath fallback (observe (n := n)) (0 : ℝ) =
    chamberReadout fallback ∘ observe 0 from liveCarrierPath_observe_eq_readout fallback 0,
    ← Measure.map_map (measurable_chamberReadout fallback) (measurable_observe 0),
    R.mixture_map_zero, Measure.map_map (measurable_chamberReadout fallback) measurable_subtype_coe]
  have hid : chamberReadout fallback ∘ (Subtype.val : Chamber n → Row n) = id := by
    funext y
    exact chamberReadout_coe fallback y
  rw [hid, Measure.map_id]

end BesqRestartReference

/-- From an interior start, only identification of the actual central
transition remains: the killed BESQ stochastic source is constructed here. -/
theorem ae_chamber_of_central_transition {Ξ : Type*} [MeasurableSpace Ξ]
    {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (x : Chamber n)
    {P : Measure Ξ} {X : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hLaw : HasMarkovLaw P X Q) (hStart : ∀ᵐ ω ∂P, X 0 ω = x.val)
    (hDensity : ∀ t : Time, 0 < t → ∀ z : Chamber n,
      HasDensityOn (Q.kernel t z.val) volume (positiveChamber n) (centralSpectralDensity ν t z.val))
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ positiveChamber n := by
  obtain ⟨R⟩ := BesqRestartReference.exists_reference n ν hν
  exact (R.deterministicSource hν x).ae_chamber_of_central_density hν hLaw hStart hDensity hCont

/-- From arbitrary starts, fixed-time simplicity and the identified central
transition give simultaneous positive-time collision and zero avoidance.
All required random-start killed BESQ sources are canonical path mixtures. -/
theorem ae_positive_time_chamber_of_central_transition {Ξ : Type*} [MeasurableSpace Ξ]
    {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (fallback : Chamber n)
    {P : Measure Ξ} {X : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hLaw : HasMarkovLaw P X Q)
    (hFixed : ∀ s : Time, 0 < s → ∀ᵐ ω ∂P, X s ω ∈ positiveChamber n)
    (hDensity : ∀ t : Time, 0 < t → ∀ z : Chamber n,
      HasDensityOn (Q.kernel t z.val) volume (positiveChamber n) (centralSpectralDensity ν t z.val))
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : Time, 0 < t → X t ω ∈ positiveChamber n := by
  let := hLaw.1
  obtain ⟨R⟩ := BesqRestartReference.exists_reference n ν hν
  let ρ (k : ℕ) := P.map (fun ω => chamberReadout fallback (X (chamberRestartTime k) ω))
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := by dsimp [ρ]; infer_instance
  let S (k : ℕ) := R.randomSourceForLaw hν fallback (ρ k)
  apply ae_positive_time_chamber_of_central_density hν fallback S hLaw hFixed ?_ hDensity hCont
  intro k
  exact (R.randomSourceForLaw_initial hν fallback (ρ k)).symm

end MatrixBMDrift
