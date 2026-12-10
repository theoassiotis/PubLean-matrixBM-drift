module

public import InfiniteDyson.LowerEnvelopeDriftPassage

/-! Density and moment regularity of the actual lower limit, the second
half of Assiotis–Li arXiv:2609.26386v1, Proposition 8.15.
The block estimate is deterministic and checked. Only Tsai Lemma 6.4 is
used as a named density-propagation input. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section
universe u

theorem UniformGapLowerDensity.of_le {ρ δ : ℝ} {l : Time → ℤ → ℝ}
    (h : UniformGapLowerDensity ρ l) (hδ : δ ≤ ρ) : UniformGapLowerDensity δ l := by
  intro T ε hε
  obtain ⟨M, hM⟩ := h T ε hε
  exact ⟨M, fun m hm hm0 t ht => (sub_le_sub_right hδ ε).trans (hM m hm hm0 t ht)⟩

/-- The paper's uniform block lower bound follows from any regular lower
path of strictly larger density. All scales beyond the compact-dependent
threshold are retained, and the blocks are the actual rounded Tsai blocks. -/
theorem uniformTsaiBlockLowerDensity_of_regular_lower
    {x : Time → ℤ → ℝ} {q : Time → ℤ → ℝ} {κ ρ p δ : ℝ}
    (h : RegularGapPath κ ρ p x) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hδ : δ < ρ) (hcomp : ∀ t i, realGaps (x t) i ≤ q t i) :
    UniformTsaiBlockLowerDensity κ δ q := by
  intro T
  obtain ⟨D₀, M, hDM⟩ := h.2.2 T
  let D := max D₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  have hgap (t : Time) (ht : t ≤ T) : GapControls κ ρ p (realGaps (x t)) D M := by
    intro m hm
    exact ⟨((hDM t ht m hm).1).trans (le_max_left _ _), (hDM t ht m hm).2⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * (2 : ℝ)^(1/κ) * D / (ρ-δ))
  refine ⟨max K 2, le_max_right _ _, ?_⟩
  intro k hk b t ht
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkreal : (K : ℝ) ≤ k := by exact_mod_cast (le_max_left K 2).trans hk
  have hscale : 2 * (2 : ℝ)^(1/κ) * D / (k : ℝ) ≤ ρ-δ := by
    apply (div_le_iff₀ hkpos).mpr
    exact (div_le_iff₀ (sub_pos.mpr hδ)).mp (hK.trans hkreal) |>.trans_eq (mul_comm _ _)
  have hb := tsaiGapBlock_lower_of_gapControls hκ hκ1 hk2 hD (h.1 t) (hgap t ht) b
  calc
    δ * (tsaiGapBlock (1/κ) k b).card ≤
        (ρ - 2 * (2 : ℝ)^(1/κ) * D/(k : ℝ)) * (tsaiGapBlock (1/κ) k b).card :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    _ ≤ intervalGapMass (realGaps (x t)) _ _ := hb
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hcomp t i)

/-- The canonical particle solution gives an actual adapted regular gap
solution in every smaller lower-density class. -/
theorem RegularDysonSolution.lowerDensityGapSolution
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {β κ ρ p γ δ : ℝ} {x : ℤ → ℝ}
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hB : BrownianFamily P F B) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hδ : δ ≤ ρ) :
    LowerDensityGapSolution P F B (fun i t ω => realGaps (fun j => Y j t ω) i) β δ x := by
  refine ⟨fun i t => (hY.1 (i+1) t).sub (hY.1 i t), ?_⟩
  filter_upwards [hY.2, hY.ae_absolute_gap_equation hκ hκ1 hρ,
    ae_all_iff.mpr (fun i => (hB.1 i).1.eval_zero_ae_eq_zero)] with ω hy he hb
  refine ⟨hy.2.1.2.1, fun i t => hy.2.1.1 t i, ?_,
    (hy.2.1.uniformGapLowerDensity hκ).of_le hδ, ?_⟩
  · intro i
    simpa only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero,
      hb, sub_self] using (he i).2 0
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro t
      simpa only [gapCompressionTerm_gapPrimitive_realGaps] using
        summable_gapCompression_of_regular_lower (hy.2.1.regularGaps_at t).strictMono
          (hy.2.1.regularGaps_at t) hκ hρ (fun _ => le_rfl) i
    · simpa only [absoluteAdjacentGapDrift_gapPrimitive_realGaps] using (he i).1
    · simpa only [absoluteAdjacentGapDrift_gapPrimitive_realGaps] using (he i).2

/-- A deterministic regular member at density above `3ρ/4` exists by the
given density convergence; this is the source choice of `N_*`. -/
theorem exists_lower_envelope_density_index {density : ℕ → ℝ} {ρ : ℝ} (N₀ : ℕ)
    (hρ : 0 < ρ) (hd : Tendsto density atTop (𝓝 ρ)) :
    ∃ N ≥ N₀, 3*ρ/4 < density N := by
  have hh := hd.eventually (eventually_gt_nhds (show 3*ρ/4 < ρ by linarith))
  obtain ⟨N, hN₀, hN⟩ := (hh.and (eventually_ge_atTop N₀)).exists
  exact ⟨N, hN, hN₀⟩

/-- The actual lower supremum is a continuous positive solution with the
source lower-density and block qualifications. No stochastic limit property
is assumed: its equation and continuity come from dominated passage. -/
theorem lowerEnvelopeGapProcess_solution_and_blocks
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {β κ ρ p γ : ℝ} {density shift : ℕ → ℝ} {N₀ : ℕ} {L : ℕ → Particles Ω}
    (hB : BrownianFamily P F B) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hd : ∀ N ≥ N₀, 0 < density N) (hdlim : Tendsto density atTop (𝓝 ρ))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x)
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hcmp : ∀ᵐ ω ∂P,
      (∀ i t, Monotone (fun N => realGaps (fun j => L (N+N₀) j t ω) i)) ∧
      ∀ N i t, realGaps (fun j => L (N+N₀) j t ω) i ≤ realGaps (fun j => Y j t ω) i) :
    LowerDensityGapSolution P F B (lowerEnvelopeGapProcess N₀ L) β (ρ/2) x ∧
      ∀ᵐ ω ∂P, UniformTsaiBlockLowerDensity κ (ρ/2)
        (fun t i => lowerEnvelopeGapProcess N₀ L i t ω) := by
  obtain ⟨Nstar, hNstar, hstar⟩ := exists_lower_envelope_density_index N₀ hρ hdlim
  have hstarρ : ρ/2 < density Nstar := by linarith
  have hstarcmp (ω : Ω)
      (ht : ∀ i t, lowerEnvelopeGapLimit N₀ L i t ω ≠ ⊤ ∧
        0 < lowerEnvelopeGapProcess N₀ L i t ω ∧
        (∀ N, realGaps (fun j => L (N+N₀) j t ω) i ≤ lowerEnvelopeGapProcess N₀ L i t ω) ∧
        lowerEnvelopeGapProcess N₀ L i t ω ≤ realGaps (fun j => Y j t ω) i ∧
        Tendsto (fun N => realGaps (fun j => L (N+N₀) j t ω) i) atTop
          (𝓝 (lowerEnvelopeGapProcess N₀ L i t ω))) :
      ∀ t i, realGaps (fun j => L Nstar j t ω) i ≤ lowerEnvelopeGapProcess N₀ L i t ω := by
    intro t i
    simpa only [Nat.sub_add_cancel hNstar] using (ht i t).2.2.1 (Nstar-N₀)
  constructor
  · refine ⟨lowerEnvelopeGapProcess_adapted hL, ?_⟩
    filter_upwards [ae_lower_envelope_limit_properties hL hcmp,
      ae_lower_envelope_gap_equation hκ hκ1 hd hlim hx hL hY hcmp,
      (hL N₀ le_rfl).2, (hL Nstar hNstar).2,
      ae_all_iff.mpr (fun i => (hB.1 i).1.cont),
      ae_all_iff.mpr (fun i => (hB.1 i).1.eval_zero_ae_eq_zero)] with ω ht he hl hs hb hz
    have hcont (i : ℤ) : Continuous (fun t => lowerEnvelopeGapProcess N₀ L i t ω) := by
      have hi := (intervalIntegral.continuous_primitive (he i).1 0).comp NNReal.continuous_coe
      exact ((continuous_const.add ((hb (i+1)).sub (hb i))).add (continuous_const.mul hi)).congr
        (fun t => ((he i).2 t).symm)
    refine ⟨hcont, fun i t => (ht i t).2.1, ?_,
      ((hs.2.1.uniformGapLowerDensity hκ).mono (hstarcmp ω ht)).of_le hstarρ.le, ?_⟩
    · intro i
      simpa only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero,
        hz, sub_self] using (he i).2 0
    · intro i
      refine ⟨?_, (he i).1, (he i).2⟩
      intro t
      have hmono : StrictMono (gapPrimitive (fun j => lowerEnvelopeGapProcess N₀ L j t ω)) := by
        apply strictMono_int_of_lt_succ
        intro j
        apply sub_pos.mp
        change 0 < realGaps (gapPrimitive (fun j => lowerEnvelopeGapProcess N₀ L j t ω)) j
        simpa only [realGaps_gapPrimitive] using (ht j t).2.1
      apply summable_gapCompression_of_regular_lower hmono (hl.2.1.regularGaps_at t) hκ (hd _ le_rfl)
      intro j
      simpa only [realGaps_gapPrimitive, zero_add] using (ht j t).2.2.1 0
  · filter_upwards [ae_lower_envelope_limit_properties hL hcmp, (hL Nstar hNstar).2] with ω ht hs
    exact uniformTsaiBlockLowerDensity_of_regular_lower hs.2.1 hκ hκ1 hstarρ (hstarcmp ω ht)

end
end InfiniteDyson
