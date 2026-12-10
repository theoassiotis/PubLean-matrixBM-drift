module

public import InfiniteDyson.LowerEnvelopeMonotoneLimit

/-! The dominated infinite-drift argument for the lower envelope in
Assiotis–Li, arXiv:2609.26386v1, Proposition 8.15, after (8.19).
The first regular lower member controls both infinite tails, and the
canonical regular process supplies the distinguished-gap compact cap. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section
universe u

@[simp] theorem gapCompressionTerm_gapPrimitive_realGaps (x : ℤ → ℝ) (i k : ℤ) :
    gapCompressionTerm (gapPrimitive (realGaps x)) i k = gapCompressionTerm x i k := by
  simp only [gapCompressionTerm, realGaps_gapPrimitive, gapPrimitive_realGaps,
    sub_sub_sub_cancel_right]

@[simp] theorem absoluteAdjacentGapDrift_gapPrimitive_realGaps (x : ℤ → ℝ) (i : ℤ) :
    absoluteAdjacentGapDrift (gapPrimitive (realGaps x)) i = absoluteAdjacentGapDrift x i := by
  simp only [absoluteAdjacentGapDrift, realGaps_gapPrimitive, gapCompressionTerm_gapPrimitive_realGaps]

/-- Pointwise convergence of gap configurations passes through the whole
absolutely convergent drift using an actual regular lower majorant. -/
theorem absolute_gap_drifts_tendsto_of_regular_lower
    {X : ℕ → ℤ → ℝ} {x y : ℤ → ℝ} {κ ρ p M : ℝ} (i : ℤ)
    (hx : StrictMono x) (hy : RegularGaps κ ρ p (realGaps y))
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hgap : ∀ j, Tendsto (fun N => realGaps (X N) j) atTop (𝓝 (realGaps x j)))
    (horder : ∀ N, StrictMono (X N))
    (hcompare : ∀ N j, realGaps y j ≤ realGaps (X N) j)
    (hcap : ∀ N, realGaps (X N) i ≤ M) :
    Tendsto (fun N => absoluteAdjacentGapDrift (X N) i) atTop
      (𝓝 (absoluteAdjacentGapDrift x i)) := by
  have hs := (hy.summable_adjacentReciprocalProduct hκ hρ i).mul_left M
  have hpoint (k : ℤ) : Tendsto (fun N => gapCompressionTerm (X N) i k) atTop
      (𝓝 (gapCompressionTerm x i k)) := by
    by_cases hki : k = i
    · subst k; simp
    by_cases hki1 : k = i+1
    · subst k; simp
    apply (hgap i).div
      (((particle_differences_tendsto_of_realGaps hgap (i+1) k).abs).mul
        ((particle_differences_tendsto_of_realGaps hgap i k).abs))
    exact mul_ne_zero
      (abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => hki1 (hx.injective h).symm)))
      (abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => hki (hx.injective h).symm)))
  have hsum := tendsto_tsum_of_dominated_convergence hs hpoint
    (Eventually.of_forall (fun N k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gapCompressionTerm_nonneg
        (sub_pos.mpr ((horder N) (by omega))).le)]
      exact gapCompressionTerm_le_global_majorant (horder N) hy.strictMono (hcompare N) (hcap N)))
  exact (tendsto_const_nhds.div (hgap i)
    (ne_of_gt (sub_pos.mpr (hx (by omega))))).sub hsum

/-- The source's compact majorant for an infinite gap drift, with all
series proved summable from the regular lower configuration. -/
theorem norm_absoluteGapDrift_le_regular_majorant
    {x y : ℤ → ℝ} {κ ρ p M : ℝ} (hx : StrictMono x)
    (hy : RegularGaps κ ρ p (realGaps y)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hg : ∀ j, realGaps y j ≤ realGaps x j) {i : ℤ} (hM : realGaps x i ≤ M) :
    ‖absoluteAdjacentGapDrift x i‖ ≤
      2 / realGaps y i + M * ∑' k : ℤ, adjacentReciprocalProduct y i k := by
  have hp : 0 < realGaps x i := sub_pos.mpr (hx (by omega))
  have hM0 := hp.le.trans hM
  have hs := summable_gapCompression_of_regular_lower hx hy hκ hρ hg i
  have hb := (hy.summable_adjacentReciprocalProduct hκ hρ i).mul_left M
  have hc : (∑' k, gapCompressionTerm x i k) ≤ M * ∑' k, adjacentReciprocalProduct y i k := by
    calc
      _ ≤ ∑' k, M * adjacentReciprocalProduct y i k :=
        hs.tsum_le_tsum (fun k => gapCompressionTerm_le_global_majorant hx hy.strictMono hg hM) hb
      _ = _ := tsum_mul_left
  rw [absoluteAdjacentGapDrift, Real.norm_eq_abs]
  calc
    _ ≤ |2 / realGaps x i| + |∑' k, gapCompressionTerm x i k| := abs_sub _ _
    _ = 2 / realGaps x i + ∑' k, gapCompressionTerm x i k := by
      rw [abs_of_nonneg (div_nonneg (by norm_num) hp.le),
        abs_of_nonneg (tsum_nonneg (fun k => gapCompressionTerm_nonneg hp.le))]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (by norm_num) (hy.1 i) (hg i)) hc

/-- Adjacent subtraction of the supplied regular particle equations gives
the actual absolute gap equation, including all compact integrability. -/
theorem RegularDysonSolution.ae_absolute_gap_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {β κ ρ p γ : ℝ} {x : ℤ → ℝ}
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, ∀ i,
      (∀ a b : ℝ, IntervalIntegrable (fun r => absoluteAdjacentGapDrift
        (fun j => Y j r.toNNReal ω) i) volume a b) ∧
      ∀ t, realGaps (fun j => Y j t ω) i = realGaps x i +
        (B (i+1) t ω - B i t ω) + β/2 *
          ∫ r in (0 : ℝ)..(t : ℝ), absoluteAdjacentGapDrift (fun j => Y j r.toNNReal ω) i := by
  filter_upwards [hY.2] with ω hy
  intro i
  have hd (t : Time) : absoluteAdjacentGapDrift (fun j => Y j t ω) i =
      infiniteGapDrift (fun j => Y j t ω) i :=
    (hy.2.1.regularGaps_at t).absoluteAdjacentGapDrift_eq_infiniteGapDrift hκ hρ i
  have hc : Continuous (fun t => absoluteAdjacentGapDrift (fun j => Y j t ω) i) := by
    simpa only [hd] using hy.2.1.continuous_infiniteGapDrift hκ hκ1 hρ i
  refine ⟨fun a b => (hc.comp continuous_real_toNNReal).intervalIntegrable a b, ?_⟩
  intro t
  obtain ⟨hI₁, hEq₁⟩ := hy.2.2.2 (i+1) t
  obtain ⟨hI₀, hEq₀⟩ := hy.2.2.2 i t
  have he : (fun r : ℝ => absoluteAdjacentGapDrift (fun j => Y j r.toNNReal ω) i) =
      (fun r => (principalDrift (fun j => Y j r.toNNReal ω) (i+1)-γ) -
        (principalDrift (fun j => Y j r.toNNReal ω) i-γ)) := by
    funext r
    rw [hd]
    unfold infiniteGapDrift
    ring
  rw [he, intervalIntegral.integral_sub hI₁ hI₀]
  unfold realGaps
  linarith

/-- On one event the lower drifts converge through every finite real time
integral. The compact majorant is constructed from the fixed regular
lower member and the canonical continuous gap, not assumed. -/
theorem ae_lower_envelope_integrated_drift_limit
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {β κ ρ p γ : ℝ} {density shift : ℕ → ℝ} {N₀ : ℕ} {L : ℕ → Particles Ω}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hd : ∀ N ≥ N₀, 0 < density N)
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hcmp : ∀ᵐ ω ∂P,
      (∀ i t, Monotone (fun N => realGaps (fun j => L (N+N₀) j t ω) i)) ∧
      ∀ N i t, realGaps (fun j => L (N+N₀) j t ω) i ≤ realGaps (fun j => Y j t ω) i) :
    ∀ᵐ ω ∂P, ∀ i a₀ b₀,
      IntervalIntegrable (fun r => absoluteAdjacentGapDrift
        (lowerEnvelopeLimitPositions N₀ L r.toNNReal ω) i) volume a₀ b₀ ∧
      Tendsto (fun N => ∫ r in a₀..b₀,
        absoluteAdjacentGapDrift (fun j => L (N+N₀) j r.toNNReal ω) i) atTop
        (𝓝 (∫ r in a₀..b₀, absoluteAdjacentGapDrift
          (lowerEnvelopeLimitPositions N₀ L r.toNNReal ω) i)) := by
  filter_upwards [hcmp, ae_lower_envelope_limit_properties hL hcmp,
    ae_all_iff.mpr (fun N => (hL (N+N₀) (by omega)).2), hY.2] with ω hc ht hl hy
  have ho (N : ℕ) (t : Time) : StrictMono (fun j => L (N+N₀) j t ω) :=
    ((hl N).2.1.regularGaps_at t).strictMono
  have hz (t : Time) : StrictMono (lowerEnvelopeLimitPositions N₀ L t ω) := by
    apply strictMono_int_of_lt_succ
    intro j
    apply sub_pos.mp
    change 0 < realGaps (lowerEnvelopeLimitPositions N₀ L t ω) j
    simpa only [realGaps_lowerEnvelopeLimitPositions] using (ht j t).2.1
  have hpoint (i : ℤ) (t : Time) : Tendsto
      (fun N => absoluteAdjacentGapDrift (fun j => L (N+N₀) j t ω) i) atTop
      (𝓝 (absoluteAdjacentGapDrift (lowerEnvelopeLimitPositions N₀ L t ω) i)) := by
    apply absolute_gap_drifts_tendsto_of_regular_lower (y := fun j => L N₀ j t ω) i
      (hz t) (by simpa using (hl 0).2.1.regularGaps_at t) hκ (hd _ le_rfl)
      (fun j => by simpa only [realGaps_lowerEnvelopeLimitPositions] using (ht j t).2.2.2.2)
      (fun N => ho N t)
    · intro N j
      simpa using hc.1 j t (Nat.zero_le N)
    · exact fun N => hc.2 N i t
  intro i
  apply clamped_integrals_tendsto_of_compact_bound
    (Eventually.of_forall (fun N => by
      have hh := (hl N).2.1.continuous_infiniteGapDrift hκ hκ1 (hd _ (by omega)) i
      convert hh using 1
      funext t
      exact ((hl N).2.1.regularGaps_at t).absoluteAdjacentGapDrift_eq_infiniteGapDrift
        hκ (hd _ (by omega)) i)) (hpoint i)
  intro T
  have hbase : RegularGapPath κ (density N₀) p (fun t j => L N₀ j t ω) := by
    simpa using (hl 0).2.1
  obtain ⟨D, hD0, hD⟩ := hbase.exists_compact_reciprocalProduct_cap
    (by simpa using (hl 0).1 0) hκ (hd _ le_rfl) i T
  let M := compactPrefixAbs (fun t => realGaps (fun j => Y j t ω) i) T
  have hM0 : 0 ≤ M := compactPrefixAbs_nonneg (hy.2.1.2.1 i) T
  let A := compactPrefixAbs (fun t => 2 / realGaps (fun j => L N₀ j t ω) i) T
  have hrep : Continuous (fun t => 2 / realGaps (fun j => L N₀ j t ω) i) :=
    continuous_const.div (hbase.2.1 i) (fun t => ne_of_gt (hbase.1 t i))
  refine ⟨0, A+M*D, ?_⟩
  intro N _ t htT
  have hMN : realGaps (fun j => L (N+N₀) j t ω) i ≤ M :=
    (hc.2 N i t).trans ((le_abs_self _).trans (le_compactPrefixAbs (hy.2.1.2.1 i) htT))
  have hh := norm_absoluteGapDrift_le_regular_majorant (ho N t)
    (hbase.regularGaps_at t) hκ (hd _ le_rfl)
    (fun j => by simpa using hc.1 j t (Nat.zero_le N)) hMN
  exact hh.trans (add_le_add ((le_abs_self _).trans (le_compactPrefixAbs hrep htT))
    (mul_le_mul_of_nonneg_left (hD t htT) hM0))

/-- The actual monotone lower limit satisfies the gap ISDE from the exact
limiting initial row. This discharges the paper-specific equation passage. -/
theorem ae_lower_envelope_gap_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {β κ ρ p γ : ℝ} {density shift : ℕ → ℝ} {N₀ : ℕ} {L : ℕ → Particles Ω}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hd : ∀ N ≥ N₀, 0 < density N)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x)
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hcmp : ∀ᵐ ω ∂P,
      (∀ i t, Monotone (fun N => realGaps (fun j => L (N+N₀) j t ω) i)) ∧
      ∀ N i t, realGaps (fun j => L (N+N₀) j t ω) i ≤ realGaps (fun j => Y j t ω) i) :
    ∀ᵐ ω ∂P, ∀ i,
      (∀ a b : ℝ, IntervalIntegrable (fun r => absoluteAdjacentGapDrift
        (lowerEnvelopeLimitPositions N₀ L r.toNNReal ω) i) volume a b) ∧
      ∀ t, lowerEnvelopeGapProcess N₀ L i t ω = realGaps x i +
        (B (i+1) t ω-B i t ω) + β/2 * ∫ r in (0 : ℝ)..(t : ℝ),
          absoluteAdjacentGapDrift (lowerEnvelopeLimitPositions N₀ L r.toNNReal ω) i := by
  filter_upwards [ae_lower_envelope_limit_properties hL hcmp,
    ae_lower_envelope_integrated_drift_limit hκ hκ1 hd hL hY hcmp,
    ae_all_iff.mpr (fun N => (hL (N+N₀) (by omega)).ae_absolute_gap_equation
      hκ hκ1 (hd _ (by omega)))] with ω ht hi he
  intro i
  refine ⟨fun a b => (hi i a b).1, ?_⟩
  intro t
  have hinit : Tendsto (fun N => realGaps (lowerEnvelopePositions a (N+N₀)) i) atTop
      (𝓝 (realGaps x i)) := by
    simp only [realGaps_lowerEnvelopePositions]
    exact (infGaps_toReal_tendsto hlim hx i).comp (tendsto_add_atTop_nat N₀)
  have hr := (hinit.add_const (B (i+1) t ω-B i t ω)).add ((hi i 0 t).2.const_mul (β/2))
  have hreq : Tendsto (fun N => realGaps (fun j => L (N+N₀) j t ω) i) atTop
      (𝓝 (realGaps x i + (B (i+1) t ω-B i t ω) + β/2 * ∫ r in (0 : ℝ)..(t : ℝ),
        absoluteAdjacentGapDrift (lowerEnvelopeLimitPositions N₀ L r.toNNReal ω) i)) := by
    apply hr.congr'
    exact Eventually.of_forall (fun N => ((he N i).2 t).symm)
  exact tendsto_nhds_unique (ht i t).2.2.2.2 hreq

end
end InfiniteDyson
