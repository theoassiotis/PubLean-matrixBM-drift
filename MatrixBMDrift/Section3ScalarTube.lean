module

public import MatrixBMDrift.ConditionedOpenSupport
public import MatrixBMDrift.ConditionedRestart
public import MatrixBMDrift.Section3CompactKilledLaw
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Static compact killed support, deterministic restart, and scalar path tubes. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

abbrev scalarObserve (t : Time) (w : RealPath) : ℝ := w.val t

def shiftScalarPath (s : Time) (w : RealPath) : RealPath :=
  ⟨fun t => w.val (s+t), w.property.comp (continuous_const.add continuous_id)⟩

@[simp] theorem scalarObserve_shiftScalarPath (s t : Time) (w : RealPath) :
    scalarObserve t (shiftScalarPath s w) = scalarObserve (s+t) w := rfl

theorem measurable_scalarObserve (t : Time) : Measurable (scalarObserve t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

theorem measurable_shiftScalarPath (s : Time) : Measurable (shiftScalarPath s) := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun t => measurable_scalarObserve (s+t)

/-- The actual future path law on every event in the scalar observation history. -/
def HasScalarDeterministicPathRestart (P : Measure RealPath)
    (K : Kernel ℝ RealPath) : Prop :=
  ∀ (s : Time) (A : Set RealPath), MeasurableSet[naturalPast scalarObserve s] A →
    (P.restrict A).map (shiftScalarPath s) = K ∘ₘ (P.restrict A).map (scalarObserve s)

theorem HasScalarDeterministicPathRestart.event {P : Measure RealPath}
    {K : Kernel ℝ RealPath} (hR : HasScalarDeterministicPathRestart P K)
    (s : Time) {A B : Set RealPath}
    (hA : MeasurableSet[naturalPast scalarObserve s] A) (hB : MeasurableSet B) :
    P (A ∩ shiftScalarPath s ⁻¹' B) = ∫⁻ w in A, K (scalarObserve s w) B ∂P := by
  have h := congrArg (fun μ : Measure RealPath => μ B) (hR s A hA)
  rw [Measure.map_apply (measurable_shiftScalarPath s) hB,
    Measure.restrict_apply ((measurable_shiftScalarPath s) hB),
    Measure.bind_apply hB K.aemeasurable,
    lintegral_map (K.measurable_coe hB) (measurable_scalarObserve s)] at h
  simpa only [Set.inter_comm] using h

/-- Static open-interval survival with a prescribed open endpoint target.
The compact interval is padded inside the state interval. -/
def ScalarStaticCompactSupport (K : Kernel ℝ RealPath) (I : Set ℝ) : Prop :=
  ∀ l u : ℝ, Icc l u ⊆ I → ∀ x ∈ Ioo l u,
    ∀ t : Time, 0 < t → ∀ O : Set ℝ, IsOpen O → (O ∩ Ioo l u).Nonempty →
      0 < K x (scalarPathCompactSurvival l u t ∩ scalarObserve t ⁻¹' O)

/-- Equivalent formulation directly in terms of the actual compact killed terminal law. -/
theorem scalarStaticCompactSupport_iff_killedLaw_pos (K : Kernel ℝ RealPath) (I : Set ℝ) :
    ScalarStaticCompactSupport K I ↔
      ∀ l u : ℝ, Icc l u ⊆ I → ∀ x ∈ Ioo l u,
        ∀ t : Time, 0 < t → ∀ O : Set ℝ, IsOpen O → (O ∩ Ioo l u).Nonempty →
          0 < scalarPathCompactKilledLaw (K x) l u t O := by
  unfold ScalarStaticCompactSupport
  have he (l u : ℝ) (x : ℝ) (t : Time) (O : Set ℝ) (hO : IsOpen O) :
      scalarPathCompactKilledLaw (K x) l u t O =
        K x (scalarPathCompactSurvival l u t ∩ scalarObserve t ⁻¹' O) := by
    rw [scalarPathCompactKilledLaw,
      Measure.map_apply (measurable_scalarObserve t) hO.measurableSet,
      Measure.restrict_apply ((measurable_scalarObserve t) hO.measurableSet), inter_comm]
  constructor <;> intro h l u hlu x hx t ht O hO hON
  · rw [he l u x t O hO]
    exact h l u hlu x hx t ht O hO hON
  · rw [← he l u x t O hO]
    exact h l u hlu x hx t ht O hO hON

theorem measurableSet_scalarPathCompactSurvival_naturalPast (l u : ℝ) (T : Time) :
    MeasurableSet[naturalPast scalarObserve T] (scalarPathCompactSurvival l u T) := by
  let : MeasurableSpace RealPath := naturalPast scalarObserve T
  have hIcc : Icc (0 : Time) T = Iic T := by ext t; simp
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (hIcc ▸ isCompact_Icc)
  have h := InterlacingDiffusions.Stochastic.measurableSet_forall_mem_open_of_continuous_paths
    (fun (t : Iic T) (w : RealPath) => scalarObserve t.val w)
    (fun t => measurable_naturalPast scalarObserve t.property)
    (fun w => w.property.comp continuous_subtype_val) (isOpen_Ioo (a := l) (b := u))
  convert h using 1
  ext w
  simp [scalarPathCompactSurvival]

/-- A finite string of static boxes, joined through small open endpoint balls. -/
def scalarTubeChain (d : Time) (c : ℕ → ℝ) (a r : ℝ) : ℕ → ℕ → Set RealPath
  | _, 0 => univ
  | m, n+1 =>
    (scalarPathCompactSurvival (c m-a) (c m+a) d ∩
      scalarObserve d ⁻¹' Metric.ball (c (m+1)) r) ∩
      shiftScalarPath d ⁻¹' scalarTubeChain d c a r (m+1) n

theorem measurableSet_scalarTubeChain (d : Time) (c : ℕ → ℝ) (a r : ℝ) (m n : ℕ) :
    MeasurableSet (scalarTubeChain d c a r m n) := by
  induction n generalizing m with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    exact ((measurableSet_scalarPathCompactSurvival _ _ _).inter
      ((measurable_scalarObserve d) Metric.isOpen_ball.measurableSet)).inter
      ((measurable_shiftScalarPath d) (ih (m+1)))

/-- Finitely many overlapping boxes have positive path mass. -/
theorem scalarTubeChain_pos {K : Kernel ℝ RealPath} {I : Set ℝ}
    (hS : ScalarStaticCompactSupport K I)
    (hR : ∀ x ∈ I, HasScalarDeterministicPathRestart (K x) K)
    {d : Time} (hd : 0 < d) {c : ℕ → ℝ} {a r : ℝ}
    (hr : 0 < r) (hra : r < a)
    (hI : ∀ k, Icc (c k-a) (c k+a) ⊆ I)
    (hstep : ∀ k, dist (c (k+1)) (c k) < a)
    (m n : ℕ) {x : ℝ} (hx : dist x (c m) < r) :
    0 < K x (scalarTubeChain d c a r m n) := by
  have hxbox : x ∈ Ioo (c m-a) (c m+a) := by
    have h := (abs_lt.mp (show |x - c m| < a by simpa [Real.dist_eq] using hx.trans hra))
    constructor <;> linarith
  have hxI : x ∈ I := hI m (Ioo_subset_Icc_self hxbox)
  induction n generalizing m x with
  | zero =>
    have hp := hS (c m-a) (c m+a) (hI m) x hxbox d hd univ isOpen_univ
      ⟨c m, mem_univ _, by constructor <;> linarith [hr.trans hra]⟩
    exact hp.trans_le (measure_mono (subset_univ _))
  | succ n ih =>
    let A := scalarPathCompactSurvival (c m-a) (c m+a) d ∩
      scalarObserve d ⁻¹' Metric.ball (c (m+1)) r
    have hA : MeasurableSet[naturalPast scalarObserve d] A :=
      (measurableSet_scalarPathCompactSurvival_naturalPast _ _ _).inter
        ((measurable_naturalPast scalarObserve le_rfl) Metric.isOpen_ball.measurableSet)
    have hApos : 0 < K x A := by
      apply hS (c m-a) (c m+a) (hI m) x hxbox d hd _ Metric.isOpen_ball
      refine ⟨c (m+1), Metric.mem_ball_self hr, ?_⟩
      obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |c (m+1) - c m| < a by simpa [Real.dist_eq] using hstep m)
      constructor <;> linarith
    change 0 < K x (A ∩ shiftScalarPath d ⁻¹' scalarTubeChain d c a r (m+1) n)
    rw [(hR x hxI).event d hA (measurableSet_scalarTubeChain _ _ _ _ _ _)]
    apply (setLIntegral_pos_iff ((K.measurable_coe
      (measurableSet_scalarTubeChain _ _ _ _ _ _)).comp (measurable_scalarObserve d))).mpr
    apply hApos.trans_le
    apply measure_mono
    intro w hw
    refine ⟨?_,hw⟩
    have hwbox : scalarObserve d w ∈ Ioo (c (m+1)-a) (c (m+1)+a) := by
      have h := abs_lt.mp (show |scalarObserve d w - c (m+1)| < a by
        simpa [Real.dist_eq] using (Metric.mem_ball.mp hw.2).trans hra)
      constructor <;> linarith
    exact (ih (m+1) hw.2 hwbox (hI (m+1) (Ioo_subset_Icc_self hwbox))).ne'

/-- Each observation in a nonempty finite chain lies in one of its static boxes. -/
theorem scalarTubeChain_slice {d : Time} {c : ℕ → ℝ} {a r : ℝ}
    {m n : ℕ} (hn : 0 < n) {w : RealPath} (hw : w ∈ scalarTubeChain d c a r m n)
    {s : Time} (hs : s ≤ (n : Time)*d) :
    ∃ k : ℕ, k < n ∧ (k : Time)*d ≤ s ∧ s ≤ ((k+1 : ℕ) : Time)*d ∧
      w.val s ∈ Ioo (c (m+k)-a) (c (m+k)+a) := by
  induction n generalizing m w s with
  | zero => omega
  | succ n ih =>
    by_cases hsd : s ≤ d
    · refine ⟨0, by omega, by simp, ?_, ?_⟩
      · simpa using hsd
      · simpa using hw.1.1 s hsd
    · have hds : d ≤ s := le_of_not_ge hsd
      have hn' : 0 < n := by
        by_contra h
        have he : n = 0 := by omega
        subst n
        exact hsd (by simpa using hs)
      have htail : s-d ≤ (n : Time)*d := by
        apply (tsub_le_iff_right).mpr
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hs
      obtain ⟨k,hk,hkl,hku,hbox⟩ := ih hn' hw.2 htail
      refine ⟨k+1, by omega, ?_, ?_, ?_⟩
      · calc
          ((k+1 : ℕ) : Time)*d = (k : Time)*d+d := by push_cast; ring
          _ ≤ (s-d)+d := add_le_add hkl le_rfl
          _ = s := tsub_add_cancel_of_le hds
      · calc
          s = (s-d)+d := (tsub_add_cancel_of_le hds).symm
          _ ≤ ((k+1 : ℕ) : Time)*d+d := add_le_add hku le_rfl
          _ = ((k+1+1 : ℕ) : Time)*d := by push_cast; ring
      · simpa only [shiftScalarPath, add_tsub_cancel_of_le hds,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbox

end MatrixBMDrift
