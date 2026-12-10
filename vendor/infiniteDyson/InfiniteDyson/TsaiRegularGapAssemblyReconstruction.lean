module

public import InfiniteDyson.RegularDysonReconstruction
public import InfiniteDyson.AbsoluteGapDriftCompatibility
public import InfiniteDyson.LowerEnvelopeDensityPropagation
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Prod

/-! Recover the particle equation from a regular gap solution in the same
filtration. A countable past-time sampling defines the anchor integral on
all paths and agrees with the literal integral on regular paths. -/

@[expose] public section
open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

def tsaiGapAnchorSample (t : Time) (n j : ℕ) : Time := min t ((j : Time) / (n + 1 : ℕ))

private theorem tendsto_tsaiGapAnchorSample (t : Time) (r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    Tendsto (fun n : ℕ => (tsaiGapAnchorSample t n ⌊(n + 1 : ℕ) * r⌋₊ : Time)) atTop (𝓝 r.toNNReal) := by
  apply NNReal.tendsto_coe.mp
  rw [Real.coe_toNNReal _ hr]
  let f : ℕ → ℝ := fun n => (tsaiGapAnchorSample t n ⌊(n + 1 : ℕ) * r⌋₊ : ℝ)
  have hfloor (n : ℕ) : (⌊(n + 1 : ℕ) * r⌋₊ : ℝ) / (n + 1 : ℕ) ≤ r := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))).mpr
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)).trans_eq (mul_comm _ _)
  have hf (n : ℕ) : f n = (⌊(n + 1 : ℕ) * r⌋₊ : ℝ) / (n + 1 : ℕ) := by
    have ht : (⌊(n + 1 : ℕ) * r⌋₊ : Time) / (n + 1 : ℕ) ≤ t := by
      exact_mod_cast (hfloor n).trans hrt
    simp only [f, tsaiGapAnchorSample, min_eq_right ht, NNReal.coe_div, NNReal.coe_natCast]
  have hbound : ∀ n : ℕ, 0 ≤ r - f n ∧ r - f n ≤ 1 / (n + 1 : ℕ) := by
    intro n
    rw [hf]
    refine ⟨sub_nonneg.mpr (hfloor n), ?_⟩
    have hn : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul, div_mul_cancel₀ _ hn.ne', mul_comm r _]
    linarith only [(Nat.lt_floor_add_one ((n + 1 : ℕ) * r)).le]
  have hnLim : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hzero : Tendsto (fun n => r - f n) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hbound n).1) (fun n => (hbound n).2) hnLim
  simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := r)).sub hzero

private theorem measurable_gapPrimitive_at {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration Time m} {Q : Particles Ω} (hQ : ∀ i, Adapted F (Q i))
    {s t : Time} (hst : s ≤ t) (i : ℤ) :
    @Measurable Ω ℝ (F t) inferInstance (fun ω => gapPrimitive (fun j => Q j s ω) i) := by
  let : MeasurableSpace Ω := F t
  have h (j : ℤ) : Measurable (Q j s) := (hQ j s).mono (F.mono hst) le_rfl
  by_cases hi : 0 ≤ i
  · simpa only [gapPrimitive_of_nonneg _ hi] using
      (Finset.measurable_sum (Finset.Ico 0 i) (fun j _ => h j))
  · have hi' : i ≤ 0 := le_of_not_ge hi
    simp only [gapPrimitive_of_nonpos _ hi']
    exact (Finset.measurable_sum (Finset.Ico i 0) (fun j _ => h j)).neg

private theorem measurable_gapAnchorDrift_at {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration Time m} {Q : Particles Ω} (hQ : ∀ i, Adapted F (Q i))
    {s t : Time} (hst : s ≤ t) : @Measurable Ω ℝ (F t) inferInstance
      (fun ω => principalDrift (fun i => gapPrimitive (fun j => Q j s ω) i) 0) := by
  let : MeasurableSpace Ω := F t
  change Measurable (fun ω => limUnder atTop (fun K : ℕ =>
    principalDriftPartial (fun i => gapPrimitive (fun j => Q j s ω) i) 0 K))
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro K
  apply Measurable.stronglyMeasurable
  unfold principalDriftPartial
  exact Finset.measurable_sum _ (fun j _ =>
    ((measurable_gapPrimitive_at hQ hst 0).sub (measurable_gapPrimitive_at hQ hst j)).inv)

def tsaiGapAnchorDriftIntegral {Ω : Type*} (Q : Particles Ω) (t : Time) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), limUnder atTop (fun n : ℕ =>
    principalDrift (fun i => gapPrimitive (fun j => Q j (tsaiGapAnchorSample t n ⌊(n + 1 : ℕ) * r⌋₊) ω) i) 0)

private theorem measurable_tsaiGapAnchorDriftIntegral {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration Time m} {Q : Particles Ω} (hQ : ∀ i, Adapted F (Q i)) (t : Time) :
    @Measurable Ω ℝ (F t) inferInstance (tsaiGapAnchorDriftIntegral Q t) := by
  let : MeasurableSpace Ω := F t
  let g (n : ℕ) (z : Ω × ℕ) : ℝ :=
    principalDrift (fun i => gapPrimitive (fun j => Q j (tsaiGapAnchorSample t n z.2) z.1) i) 0
  have hg (n : ℕ) : Measurable (g n) := by
    apply measurable_from_prod_countable_left
    intro j
    change @Measurable Ω ℝ (F t) inferInstance
      (fun ω => principalDrift (fun i => gapPrimitive (fun k => Q k (tsaiGapAnchorSample t n j) ω) i) 0)
    exact measurable_gapAnchorDrift_at hQ (min_le_left _ _)
  let h (n : ℕ) (z : Ω × ℝ) : ℝ := g n (z.1, ⌊(n + 1 : ℕ) * z.2⌋₊)
  have hh (n : ℕ) : Measurable (h n) := by
    apply (hg n).comp
    exact measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_const.mul measurable_snd))
  have hlim : StronglyMeasurable (fun z : Ω × ℝ => limUnder atTop (fun n => h n z)) :=
    StronglyMeasurable.limUnder (fun n => (hh n).stronglyMeasurable)
  unfold tsaiGapAnchorDriftIntegral
  simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
  exact (hlim.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))).measurable

private theorem tsaiGapAnchorDriftIntegral_eq {Ω : Type*} {Q : Particles Ω} {ω : Ω}
    (hc : Continuous (fun t => principalDrift (fun i => gapPrimitive (fun j => Q j t ω) i) 0))
    (t : Time) :
    tsaiGapAnchorDriftIntegral Q t ω =
      ∫ r in (0 : ℝ)..(t : ℝ), principalDrift (fun i => gapPrimitive (fun j => Q j r.toNNReal ω) i) 0 := by
  unfold tsaiGapAnchorDriftIntegral
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le t.coe_nonneg] at hr
  exact ((hc.tendsto r.toNNReal).comp (tendsto_tsaiGapAnchorSample t r hr.1 hr.2)).limUnder_eq

/-- A measurable particle reconstruction using the initial anchor and the
principal drift of the anchored gap primitive. -/
def tsaiRegularGapParticleLift {Ω : Type*} (x : ℤ → ℝ) (B Q : Particles Ω) (β : ℝ) : Particles Ω :=
  fun i t ω => gapPrimitive (fun j => Q j t ω) i + (x 0 + B 0 t ω + β / 2 * tsaiGapAnchorDriftIntegral Q t ω)

@[simp] theorem realGaps_tsaiRegularGapParticleLift {Ω : Type*}
    (x : ℤ → ℝ) (B Q : Particles Ω) (β : ℝ) (t : Time) (ω : Ω) :
    realGaps (fun i => tsaiRegularGapParticleLift x B Q β i t ω) = fun i => Q i t ω := by
  simp only [tsaiRegularGapParticleLift, realGaps_add_const, realGaps_gapPrimitive]

/-- A regular gap solution gives the exact unshifted regular Dyson equation
on its original probability space with the original filtration. -/
theorem LowerDensityGapSolution.regularDysonSolution_of_regularGapPath
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B Q : Particles Ω} {β κ ρ p δ : ℝ} {x : ℤ → ℝ}
    (hQ : LowerDensityGapSolution P F B Q β δ x) (hB : BrownianFamily P F B)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (hReg : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => Q i t ω))) :
    RegularDysonSolution P F B β κ ρ p 0 x (tsaiRegularGapParticleLift x B Q β) := by
  let X := tsaiRegularGapParticleLift x B Q β
  have hXa : ∀ i, Adapted F (X i) := by
    intro i t
    let : MeasurableSpace Ω := F t
    exact (measurable_gapPrimitive_at hQ.1 (le_refl t) i).add
      ((measurable_const.add ((hB.1 0).2 t)).add
        (measurable_const.mul (measurable_tsaiGapAnchorDriftIntegral hQ.1 t)))
  have hReg' : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t i => X i t ω) := hReg.mono (fun ω h => by
    simpa only [X, RegularGapPath, realGaps_tsaiRegularGapParticleLift, realGaps_gapPrimitive] using h)
  have hDrift (t : Time) (ω : Ω) (i : ℤ) :
      principalDrift (fun j => X j t ω) i =
        principalDrift (fun j => gapPrimitive (fun k => Q k t ω) j) i := by
    simp only [X, tsaiRegularGapParticleLift, principalDrift_add_const]
  apply regularDysonSolution_of_anchor_and_adjacent_gaps (X := X) hXa hReg' (hB.1 0).1.cont hκ hκ₁ hρ
  · filter_upwards [hReg] with ω hRegω
    intro t
    have hc := hRegω.continuous_principalDrift hκ hκ₁ hρ 0
    simp only [sub_zero, X, tsaiRegularGapParticleLift, gapPrimitive_zero, zero_add,
      principalDrift_add_const]
    rw [tsaiGapAnchorDriftIntegral_eq hc]
  · filter_upwards [hReg, hQ.2] with ω hRegω hQω
    intro i t
    have hAbs (r : ℝ) : absoluteAdjacentGapDrift (gapPrimitive (fun j => Q j r.toNNReal ω)) i =
        principalDrift (fun j => gapPrimitive (fun k => Q k r.toNNReal ω) j) (i+1) -
        principalDrift (fun j => gapPrimitive (fun k => Q k r.toNNReal ω) j) i :=
      (hRegω.regularGaps_at r.toNNReal).absoluteAdjacentGapDrift_eq_infiniteGapDrift hκ hρ i
    simp only [X, realGaps_tsaiRegularGapParticleLift, hDrift]
    simpa only [hAbs] using (hQω.2.2.2.2 i).2.2 t

end
end InfiniteDyson
