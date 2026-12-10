module

public import MatrixBMDrift.BesqCanonicalPath
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory ProbabilityTheory Preorder
open scoped NNReal ENNReal
namespace MatrixBMDrift
private theorem map_compProd_comap {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [IsFiniteMeasure μ] (κ : Kernel B C) [IsMarkovKernel κ]
    (f : A → B) (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (fun p => (f p.1, p.2)) = μ.map f ⊗ₘ κ := by
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS,
    Measure.compProd_apply (hS.preimage (by fun_prop)),
    Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  rfl

/-- A countable sequence of prescribed adjacent couplings is realized by a
probability law whenever the two one-coordinate marginals agree. This is the
countable projective extension obtained by disintegration and Ionescu--Tulcea. -/
theorem exists_sequence_law_of_couplings {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (ρ : ℕ → Measure (E × E)) [∀ n, IsProbabilityMeasure (ρ n)]
    (hfst : ∀ n, (ρ n).fst = μ n) (hsnd : ∀ n, (ρ n).snd = μ (n+1)) :
    ∃ Q : Measure (ℕ → E), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (fun w => w n) = μ n) ∧
      ∀ n, Q.map (fun w => (w n, w (n+1))) = ρ n := by
  let κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → E) E := fun n =>
    (ρ n).condKernel.comap (fun w => w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
  let Q := Kernel.trajMeasure (X := fun _ => E) (μ 0) κ
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hstep (n : ℕ) :
      Q.map (fun w => (w n, w (n+1))) =
        Q.map (fun w => w n) ⊗ₘ (ρ n).condKernel := by
    have hh := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => E) (μ₀ := μ 0) (κ := κ) (a := n)
    have hh' := congrArg (fun ν => ν.map
      (fun p : ((i : Finset.Iic n) → E) × E =>
        (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩, p.2))) hh
    rw [map_compProd_comap _ _ _ (measurable_pi_apply _),
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at hh'
    exact hh'.symm
  have hzero : Q.map (fun w => w 0) = μ 0 := by
    change (Kernel.traj (X := fun _ => E) κ 0 ∘ₘ (μ 0).map (MeasurableEquiv.piUnique _).symm).map _ = _
    rw [Measure.map_comp _ _ (measurable_pi_apply _)]
    have he : (fun w : ℕ → E => w 0) =
        (fun w : (i : Finset.Iic 0) → E => w ⟨0, by simp⟩) ∘ frestrictLe 0 := rfl
    rw [he, Kernel.map_comp_right _ (measurable_frestrictLe 0) (measurable_pi_apply _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
      Kernel.id_map, Measure.deterministic_comp_eq_map,
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
    all_goals exact measurable_pi_apply _
  have hm : ∀ n, Q.map (fun w => w n) = μ n := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih =>
      have hh := congrArg Measure.snd (hstep n)
      rw [ih, ← hfst n, Measure.disintegrate, hsnd n] at hh
      change (Q.map (fun w => (w n, w (n+1)))).map Prod.snd = _ at hh
      rw [Measure.map_map measurable_snd (by fun_prop)] at hh
      exact hh
  refine ⟨Q,hQ,hm,?_⟩
  intro n
  rw [hstep n, hm n, ← hfst n, Measure.disintegrate]

/-- A continuous path frozen after the given horizon. -/
def clampContinuousPath (T : Time) (w : C(Time, ℝ)) : C(Time, ℝ) :=
  ⟨fun t => w (min t T), w.continuous.comp (continuous_id.min continuous_const)⟩

@[simp] theorem clampContinuousPath_apply (T : Time) (w : C(Time, ℝ)) (t : Time) :
    clampContinuousPath T w t = w (min t T) := rfl

theorem measurable_clampContinuousPath (T : Time) : Measurable (clampContinuousPath T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval _

@[simp] theorem clampContinuousPath_clamp (S T : Time) (w : C(Time, ℝ)) :
    clampContinuousPath S (clampContinuousPath T w) = clampContinuousPath (min S T) w := by
  ext t
  simp only [clampContinuousPath_apply, min_assoc]

def CompatibleHorizonPaths (w : ℕ → C(Time, ℝ)) : Prop :=
  ∀ n : ℕ, clampContinuousPath n (w (n+1)) = w n

private theorem measurableSet_compatibleHorizonPaths :
    MeasurableSet {w | CompatibleHorizonPaths w} := by
  simpa only [CompatibleHorizonPaths, ofPred_forall, Function.comp_apply] using
    MeasurableSet.iInter fun n : ℕ => measurableSet_eq_fun
    ((measurable_clampContinuousPath n).comp (measurable_pi_apply (n+1)))
    (measurable_pi_apply n)

private theorem compatibleHorizonPaths_eval {w : ℕ → C(Time, ℝ)}
    (hw : CompatibleHorizonPaths w) {m n : ℕ} (hmn : m ≤ n)
    {t : Time} (ht : t ≤ m) : w m t = w n t := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [ih]
    have hh := congrArg (fun p : C(Time, ℝ) => p t) (hw n)
    simpa only [clampContinuousPath_apply,
      min_eq_left (ht.trans (Nat.cast_le.mpr hmn))] using hh.symm

def glueHorizonValues (w : ℕ → C(Time, ℝ)) (t : Time) : ℝ :=
  w (Nat.ceil t) t

private theorem glueHorizonValues_eq {w : ℕ → C(Time, ℝ)}
    (hw : CompatibleHorizonPaths w) {n : ℕ} {t : Time} (ht : t ≤ n) :
    glueHorizonValues w t = w n t := by
  exact compatibleHorizonPaths_eval hw (Nat.ceil_le.mpr ht) (Nat.le_ceil t)

theorem continuous_glueHorizonValues {w : ℕ → C(Time, ℝ)}
    (hw : CompatibleHorizonPaths w) : Continuous (glueHorizonValues w) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  apply (w n).continuous.continuousAt.congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds hn] with u hu
  exact glueHorizonValues_eq hw hu.le

/-- The measurable gluing map uses the unique compatible continuous path,
and the zero path outside the measurable compatibility event. -/
def glueContinuousHorizonPaths (w : ℕ → C(Time, ℝ)) : C(Time, ℝ) := by
  classical
  exact if hw : CompatibleHorizonPaths w then
    ⟨glueHorizonValues w, continuous_glueHorizonValues hw⟩ else 0

theorem measurable_glueContinuousHorizonPaths : Measurable glueContinuousHorizonPaths := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have heq : (fun w => (glueContinuousHorizonPaths w) t) =
      fun w => if CompatibleHorizonPaths w then glueHorizonValues w t else 0 := by
    funext w
    simp only [glueContinuousHorizonPaths]
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite measurableSet_compatibleHorizonPaths
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply (Nat.ceil t))) measurable_const

private theorem clamp_glueContinuousHorizonPaths {w : ℕ → C(Time, ℝ)}
    (hw : CompatibleHorizonPaths w) (n : ℕ) :
    clampContinuousPath n (glueContinuousHorizonPaths w) = w n := by
  classical
  ext t
  change (glueContinuousHorizonPaths w) (min t n) = w n t
  rw [glueContinuousHorizonPaths, dite_eq_left hw]
  change glueHorizonValues w (min t n) = w n t
  rw [glueHorizonValues_eq hw (min_le_right _ _)]
  have hh := congrArg (fun p : C(Time, ℝ) => p t) (hw n)
  have hh' := congrArg (fun p : C(Time, ℝ) => p (min t n)) (hw n)
  simp only [clampContinuousPath_apply, min_assoc, min_self] at hh hh'
  exact hh'.symm.trans hh

/-- Consistent finite-horizon continuous path probabilities extend to a
single probability on global continuous paths. The proof uses only countably
many integer horizons, so no uncountable-product regularity theorem is needed. -/
theorem exists_continuousPath_law_of_consistent_clamps
    (μ : ℕ → Measure C(Time, ℝ)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ n : ℕ, (μ (n+1)).map (clampContinuousPath n) = μ n) :
    ∃ Q : Measure C(Time, ℝ), IsProbabilityMeasure Q ∧
      ∀ n : ℕ, Q.map (clampContinuousPath n) = μ n := by
  let ρ : ℕ → Measure (C(Time, ℝ) × C(Time, ℝ)) := fun n =>
    (μ (n+1)).map (fun w => (clampContinuousPath n w,w))
  have hmap (n : ℕ) : Measurable (fun w : C(Time, ℝ) => (clampContinuousPath n w,w)) := by
    simpa only [id_eq] using (measurable_clampContinuousPath n).prodMk measurable_id
  have hρprob : ∀ n, IsProbabilityMeasure (ρ n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hmap n).aemeasurable).mpr inferInstance
  letI := hρprob
  have hfst (n : ℕ) : (ρ n).fst = μ n := by
    change ((μ (n+1)).map _).map Prod.fst = _
    rw [Measure.map_map measurable_fst
      (hmap n)]
    exact hμ n
  have hsnd (n : ℕ) : (ρ n).snd = μ (n+1) := by
    change ((μ (n+1)).map _).map Prod.snd = _
    rw [Measure.map_map measurable_snd
      (hmap n)]
    exact Measure.map_id
  obtain ⟨R,hR,hm,hj⟩ := exists_sequence_law_of_couplings μ ρ hfst hsnd
  letI := hR
  have hgood : ∀ᵐ w ∂R, CompatibleHorizonPaths w := by
    rw [show (fun w => CompatibleHorizonPaths w) =
      (fun w => ∀ n : ℕ, clampContinuousPath n (w (n+1)) = w n) from rfl, ae_all_iff]
    intro n
    have hS : MeasurableSet {p : C(Time, ℝ) × C(Time, ℝ) |
        clampContinuousPath n p.2 = p.1} :=
      measurableSet_eq_fun ((measurable_clampContinuousPath n).comp measurable_snd) measurable_fst
    have hh : ∀ᵐ p ∂ρ n, clampContinuousPath n p.2 = p.1 := by
      apply (ae_map_iff
        (hmap n).aemeasurable hS).mpr
      exact ae_of_all _ fun _ => rfl
    rw [← hj n] at hh
    exact (ae_map_iff (by fun_prop) hS).mp hh
  refine ⟨R.map glueContinuousHorizonPaths, inferInstance, ?_⟩
  intro n
  rw [Measure.map_map (measurable_clampContinuousPath n) measurable_glueContinuousHorizonPaths]
  calc R.map (clampContinuousPath n ∘ glueContinuousHorizonPaths)
    _ = R.map (fun w => w n) := Measure.map_congr (hgood.mono fun w hw =>
      clamp_glueContinuousHorizonPaths hw n)
    _ = μ n := hm n

/-- The corresponding frozen path in the project's canonical path carrier. -/
def clampRealPath (T : Time) (w : RealPath) : RealPath :=
  ⟨fun t => w.val (min t T), w.property.comp (continuous_id.min continuous_const)⟩

theorem measurable_clampRealPath (T : Time) : Measurable (clampRealPath T) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact (measurable_pi_apply (min t T)).comp measurable_subtype_coe

@[simp] theorem clampRealPath_apply (T : Time) (w : RealPath) (t : Time) :
    (clampRealPath T w).val t = w.val (min t T) := rfl

/-- A consistent family of actual finite-horizon continuous-path probabilities
has a global continuous-path probability with every prescribed real horizon. -/
theorem exists_realPath_law_of_consistent_clamps
    (ν : Time → Measure RealPath) [∀ T, IsProbabilityMeasure (ν T)]
    (hν : ∀ S T : Time, S ≤ T → (ν T).map (clampRealPath S) = ν S) :
    ∃ Q : Measure RealPath, IsProbabilityMeasure Q ∧
      ∀ T : Time, Q.map (clampRealPath T) = ν T := by
  let e := MeasurableEquiv.continuousMapToFun Time ℝ
  let μ : ℕ → Measure C(Time, ℝ) := fun n => (ν n).map e.symm
  have hmprob : ∀ n, IsProbabilityMeasure (μ n) := fun n => inferInstance
  letI := hmprob
  have hm (n : ℕ) : (μ (n+1)).map (clampContinuousPath n) = μ n := by
    simp only [μ, Nat.cast_add, Nat.cast_one]
    change ((ν ((n : Time)+1)).map e.symm).map _ = (ν n).map e.symm
    rw [Measure.map_map (measurable_clampContinuousPath n) e.symm.measurable]
    have hh := congrArg (fun ρ : Measure RealPath => ρ.map e.symm)
      (hν n (n+1) (by exact_mod_cast n.le_succ))
    rw [Measure.map_map e.symm.measurable (measurable_clampRealPath n)] at hh
    exact hh
  obtain ⟨R,hR,hRm⟩ := exists_continuousPath_law_of_consistent_clamps μ hm
  letI := hR
  refine ⟨R.map e, inferInstance, ?_⟩
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hh := congrArg (fun ρ : Measure C(Time, ℝ) => ρ.map e) (hRm n)
  change (R.map (clampContinuousPath n)).map e = ((ν n).map e.symm).map e at hh
  rw [Measure.map_map e.measurable (measurable_clampContinuousPath n),
    Measure.map_map e.measurable e.symm.measurable] at hh
  simp only [e.apply_symm_apply, Function.comp_def] at hh
  change R.map (fun w => e (clampContinuousPath n w)) = (ν n).map id at hh
  rw [Measure.map_id] at hh
  have hh' : (R.map e).map (clampRealPath n) = ν n := by
    rw [Measure.map_map (measurable_clampRealPath n) e.measurable]
    exact hh
  have hhh := congrArg (fun ρ : Measure RealPath => ρ.map (clampRealPath T)) hh'
  rw [hν T n hn.le,
    Measure.map_map (measurable_clampRealPath T) (measurable_clampRealPath n)] at hhh
  have heq : clampRealPath T ∘ clampRealPath n = clampRealPath T := by
    funext w
    apply Subtype.ext
    funext t
    simp only [Function.comp_apply,clampRealPath_apply,min_assoc,min_eq_left hn.le]
  rw [heq] at hhh
  exact hhh

end MatrixBMDrift
