module
public import MatrixBMDrift.Section5DegenerateStoppedLifetime

/-! Concrete cofinal original-space clocks, with random finite boxes that
always contain the actual initial arrays. No bounded-initial-law hypothesis
is required. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
namespace MatrixBMDrift

def degenerateStoppedRadius {Ω : Type*} {n : ℕ}
    (X Y : Time → Ω → HalfArray n) (k : ℕ) (ω : Ω) : ℝ :=
  (k+1:ℝ)+‖X 0 ω‖+‖Y 0 ω‖

def degenerateStoppedBoxSensor {Ω : Type*} {n : ℕ}
    (X Y : Time → Ω → HalfArray n) (q : Time → Ω → ℝ) (k : ℕ) (t : Time) (ω : Ω) : ℝ :=
  min (q t ω) (min (degenerateStoppedRadius X Y k ω-‖X t ω‖)
    (degenerateStoppedRadius X Y k ω-‖Y t ω‖))

theorem degenerateStoppedRadius_positive {Ω : Type*} {n : ℕ}
    (X Y : Time → Ω → HalfArray n) (k : ℕ) (ω : Ω) :
    0<degenerateStoppedRadius X Y k ω := by
  unfold degenerateStoppedRadius
  positivity

/-- The concrete joint box sensor remains adapted to the SAME named
original filtration; its finite random radius uses only time-zero values. -/
theorem degenerateStoppedBoxSensor_adapted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {ℱ : Filtration Time mΩ}
    {X Y : Time → Ω → HalfArray n} {q : Time → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y) (hq : StronglyAdapted ℱ q) (k : ℕ) :
    StronglyAdapted ℱ (degenerateStoppedBoxSensor X Y q k) := by
  intro t
  have hR : StronglyMeasurable[ℱ t] (degenerateStoppedRadius X Y k) :=
    (stronglyMeasurable_const.add ((hX 0).norm.mono (ℱ.mono bot_le))).add
      ((hY 0).norm.mono (ℱ.mono bot_le))
  exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((hq t).prodMk ((continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hR.sub (hX t).norm).prodMk (hR.sub (hY t).norm))))

theorem degenerateStoppedBoxSensor_continuous
    {Ω : Type*} {n : ℕ} {X Y : Time → Ω → HalfArray n} {q : Time → Ω → ℝ}
    (k : ℕ) (ω : Ω) (hX : Continuous (fun t => X t ω))
    (hY : Continuous (fun t => Y t ω)) (hq : Continuous (fun t => q t ω)) :
    Continuous (fun t => degenerateStoppedBoxSensor X Y q k t ω) :=
  hq.min ((continuous_const.sub hX.norm).min (continuous_const.sub hY.norm))

/-- Both arrays stay strictly within the slightly wider artificial walls,
including the endpoint of the actual raw closed exit. -/
theorem degenerateStoppedBoxSensor_bounds
    {Ω : Type*} {n : ℕ} {X Y : Time → Ω → HalfArray n} {q : Time → Ω → ℝ}
    (k : ℕ) (T : Time) (ω : Ω) (hX : Continuous (fun t => X t ω))
    (hY : Continuous (fun t => Y t ω)) (hq : Continuous (fun t => q t ω))
    (hq0 : 0≤q 0 ω) :
    ∀ t ≤ boundedClosedExitTime (degenerateStoppedBoxSensor X Y q k) T ω,
      ∀ j : Particle n,
        (-(degenerateStoppedRadius X Y k ω+1)<X t ω j.1 j.2 ∧
          X t ω j.1 j.2<degenerateStoppedRadius X Y k ω+1) ∧
        (-(degenerateStoppedRadius X Y k ω+1)<Y t ω j.1 j.2 ∧
          Y t ω j.1 j.2<degenerateStoppedRadius X Y k ω+1) := by
  have hInit : 0≤degenerateStoppedBoxSensor X Y q k 0 ω := by
    apply le_min hq0
    unfold degenerateStoppedRadius
    exact le_min (by linarith [norm_nonneg (Y 0 ω)]) (by linarith [norm_nonneg (X 0 ω)])
  intro t ht j
  have hh := closedExit_sensor_nonneg_through _ T ω
    (degenerateStoppedBoxSensor_continuous k ω hX hY hq) hInit t ht
  have hb := (le_min_iff.mp (le_min_iff.mp hh).2)
  have hnx := (norm_le_pi_norm (X t ω j.1) j.2).trans (norm_le_pi_norm (X t ω) j.1)
  have hny := (norm_le_pi_norm (Y t ω j.1) j.2).trans (norm_le_pi_norm (Y t ω) j.1)
  rw [Real.norm_eq_abs] at hnx hny
  obtain ⟨hlx,hux⟩ := abs_le.mp hnx
  obtain ⟨hly,huy⟩ := abs_le.mp hny
  constructor <;> constructor <;> linarith only [hb.1,hb.2,hlx,hux,hly,huy]

/-- Every compact live prefix is captured by one concrete expanding box
clock. The source sensor need only be positive on that prefix. -/
theorem degenerateStoppedBoxSensor_covers
    {Ω : Type*} {n : ℕ} {X Y : Time → Ω → HalfArray n} {q : Time → Ω → ℝ}
    (ω : Ω) (t : Time) (hX : Continuous (fun s => X s ω))
    (hY : Continuous (fun s => Y s ω)) (hq : ∀ s ≤ t, 0<q s ω) :
    ∃ k : ℕ, t ≤ boundedClosedExitTime (degenerateStoppedBoxSensor X Y q k) (k+1) ω := by
  obtain ⟨CX,hCX⟩ := (isCompact_Icc.image hX).isBounded.exists_norm_le
  obtain ⟨CY,hCY⟩ := (isCompact_Icc.image hY).isBounded.exists_norm_le
  obtain ⟨k,hk⟩ := exists_nat_gt (max (t:ℝ) (max CX CY))
  have htK : t≤(k+1:Time) := by
    have hh : (t:ℝ)<k := (le_max_left _ _).trans_lt hk
    exact_mod_cast hh.le.trans (by norm_num : (k:ℝ)≤k+1)
  have hPos : ∀ s ≤ t, 0<degenerateStoppedBoxSensor X Y q k s ω := by
    intro s hs
    have hx := hCX (X s ω) (mem_image_of_mem _ (show s∈Icc 0 t from ⟨bot_le,hs⟩))
    have hy := hCY (Y s ω) (mem_image_of_mem _ (show s∈Icc 0 t from ⟨bot_le,hs⟩))
    have hkx : CX<(k:ℝ) := (le_max_right _ _).trans_lt hk |>.trans_le' (le_max_left _ _)
    have hky : CY<(k:ℝ) := (le_max_right _ _).trans_lt hk |>.trans_le' (le_max_right _ _)
    apply lt_min (hq s hs)
    unfold degenerateStoppedRadius
    exact lt_min (by linarith [norm_nonneg (X 0 ω),norm_nonneg (Y 0 ω)])
      (by linarith [norm_nonneg (X 0 ω),norm_nonneg (Y 0 ω)])
  refine ⟨k,?_⟩
  unfold boundedClosedExitTime
  apply le_csInf ⟨(k+1:Time),Or.inr (mem_singleton _)⟩
  intro s hs
  rcases hs with hs | hs
  · by_contra hn
    exact (not_le_of_gt (hPos s (le_of_lt (lt_of_not_ge hn)))) hs.2
  · exact (mem_singleton_iff.mp hs) ▸ htK

end MatrixBMDrift
