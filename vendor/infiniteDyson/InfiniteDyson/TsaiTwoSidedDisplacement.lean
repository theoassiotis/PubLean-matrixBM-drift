module

public import InfiniteDyson.TsaiDisplacementConstants
public import InfiniteDyson.TsaiGapReflection

/-! Actual two-sided finite-system displacement, completing Assiotis–Li,
arXiv:2609.26386v1, Lemma 8.17 after (8.50). The reflected common event
and reflected finite SDE are derived, not imposed as extra hypotheses. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The complete all-system two-sided bound on one compact horizon.
The original common block event and original lower comparison suffice;
reflection supplies every negative-target input automatically. -/
theorem ae_uniform_two_sided_weighted_gap_displacement
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time mΩ}
    {B : Particles Ω} {XN : ℕ → Particles Ω} {a : ℕ → FiniteRow} {xlim : ℤ → ℝ}
    {β κ ρ Cl : ℝ} (hB : BrownianFamily P F B) (hβ : 0 ≤ β)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) (hCl : 0 ≤ Cl)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hinit : ∀ N i, i ∈ Finset.Ico (a N).left (a N).right → realGaps (a N).positions i ≤ Cl)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (xlim i : EReal)))
    {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (Q : Fin (n+1) → ℤ → Time → Ω → ℝ)
    (hQ : ∀ j i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i+1) t ω-
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω)
    (ell : ℤ → Time → Ω → ℝ)
    (hbelow : ∀ᵐ ω ∂P, ∀ N t, t ≤ T → ∀ i ∈ Finset.Ico (a N).left (a N).right,
      ell i t ω ≤ realGaps (fun z => XN N z t ω) i)
    (hcommon : ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, TsaiCommonBlockBounds κ ρ β T n Q ell B k ω) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ N t, t ≤ T → ∀ target : ℤ, target ≠ 0 →
      |(target : ℝ)|^(κ-1)*|finiteGapDisplacement (a N).left (a N).right
        (fun i => realGaps (fun z => XN N z t ω) i-realGaps (a N).positions i) target| ≤ C := by
  have hpos := ae_uniform_positive_weighted_gap_displacement hB hβ hκ hκ1 hρ hCl
    hXN hinit hlim hT hn Q hQ ell hbelow hcommon
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  have href := ae_uniform_positive_weighted_gap_displacement
    (a := fun N => (a N).reflection) (XN := fun N => particleReflection (XN N))
    (xlim := rowReflection xlim) hB.reflection hβ hκ hκ1 hρ hCl
    (fun N => (hXN N).reflection_row)
    (fun N => reflected_initial_gap_bound (a N).positions (hinit N))
    (padded_tendsto_reflection hlim) hT hn (besselGapReflection Q) (reflected_bessel_gap_paths hQ)
    (gapFieldReflection ell) (ae_reflected_gap_lower_bound hbelow)
    (ae_tsai_common_block_event_reflection hθ hcommon)
  filter_upwards [hpos, href] with ω hp hm
  obtain ⟨Cp, hCp, hp⟩ := hp
  obtain ⟨Cm, hCm, hm⟩ := hm
  refine ⟨Cp+Cm, add_nonneg hCp hCm, ?_⟩
  intro N t ht target htarget
  apply two_sided_finite_gap_bound_of_positive_reflection hCp hCm (hp N t ht) ?_ target htarget
  intro r hr
  have hh := hm N t ht r hr
  change (r : ℝ)^(κ-1)*|positiveFiniteGapDisplacement (-(a N).right) (-(a N).left)
    (fun i => realGaps (rowReflection (fun z => XN N z t ω)) i-realGaps (rowReflection (a N).positions) i) r| ≤ Cm at hh
  simpa only [realGaps_rowReflection] using! hh

/-- Every supplied finite solution has an all-target compact bound, including
finite rows discarded before the common central buffers are present. -/
theorem FiniteDysonSolution.ae_finite_two_sided_weighted_gap_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time mΩ}
    {B X : Particles Ω} {β κ : ℝ} {L U : ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β (Finset.Icc L U) x X) (hκ : κ ≤ 1) (T : Time) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ target : ℤ, target ≠ 0 →
      |(target : ℝ)|^(κ-1)*
        |finiteGapDisplacement L U (fun i => realGaps (fun j => X j t ω) i-realGaps x i) target| ≤ C := by
  filter_upwards [hX.2] with ω hω
  have hcont (i : ℤ) (hi : i ∈ Finset.Ico L U) :
      Continuous (fun t => realGaps (fun j => X j t ω) i-realGaps x i) := by
    have hi' := Finset.mem_Ico.mp hi
    have hi0 : i ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨hi'.1, hi'.2.le⟩
    have hi1 : i+1 ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ((hω.1 (i+1) hi1).sub (hω.1 i hi0)).sub continuous_const
  obtain ⟨C, hC, hbound⟩ := exists_finite_weighted_partial_sum_compact_bound (Finset.Ico L U)
    (fun i t => realGaps (fun j => X j t ω) i-realGaps x i) hcont T hκ
  exact ⟨C, hC, fun t ht target htarget =>
    hbound (gapBlock target ∩ Finset.Ico L U) Finset.inter_subset_right t ht target htarget⟩

/-- Lemma 8.17's full measurable increasing bounds from a supplied actual
regular common lower solution. Initial lower-gap domination is required
only eventually; the discarded finite systems are absorbed by compactness.
The regular lower solution is an explicit input, so this theorem asserts
no unproved infinite-dimensional existence. All Bessel constructions,
common events, finite comparisons, clipping, reflection and grid iteration
are derived by the checked preceding results. -/
theorem exists_measurable_increasing_displacement_bounds_of_regular_lower
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B Y : Particles Ω} {XN : ℕ → Particles Ω}
    {a : ℕ → FiniteRow} {xlim y : ℤ → ℝ} {β κ ρ p γ Cl : ℝ}
    (hB : BrownianFamily P F B) (hβ : 1 ≤ β)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) (hCl : 0 ≤ Cl)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hinit : ∀ N i, i ∈ Finset.Ico (a N).left (a N).right → realGaps (a N).positions i ≤ Cl)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (xlim i : EReal)))
    (hY : RegularDysonSolution P F B β κ ρ p γ y Y)
    (hstart : ∀ᶠ N in atTop, ∀ i ∈ Finset.Ico (a N).left (a N).right,
      realGaps y i ≤ realGaps (a N).positions i) :
    ∃ C : Time → Ω → ℝ,
      (∀ T, Measurable (C T)) ∧ (∀ ω, Monotone (fun T => C T ω)) ∧
      (∀ T ω, 0 ≤ C T ω) ∧
      ∀ᵐ ω ∂P, ∀ T N t, t ≤ T → ∀ target : ℤ, target ≠ 0 →
      |(target : ℝ)|^(κ-1)*|finiteGapDisplacement (a N).left (a N).right
        (fun i => realGaps (fun j => XN N j t ω) i-realGaps (a N).positions i) target| ≤ C T ω := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hstart
  have hβ0 : 0 ≤ β := by linarith
  have hcomp : ∀ᵐ ω ∂P, ∀ N t, ∀ i ∈ Finset.Ico (a (N+N₀)).left (a (N+N₀)).right,
      realGaps (fun z => Y z t ω) i ≤ realGaps (fun z => XN (N+N₀) z t ω) i := by
    exact ae_all_iff.mpr (fun N => (hXN (N+N₀)).gap_comparison_regular hβ0 hκ hκ1 hρ
      (hN₀ (N+N₀) (by omega)) hY)
  apply exists_measurable_increasing_finite_gap_displacement_bounds hXN
  intro r
  let H : Time := ((r+1 : ℕ) : Time)
  have hH : 0 < H := by dsimp only [H]; exact_mod_cast Nat.succ_pos r
  obtain ⟨n, hn, Q, hQa, hQ, hsmall, hcommon⟩ := hY.exists_tsai_common_block_event hB hβ hκ hκ1 hρ H hH
  have htail := ae_uniform_two_sided_weighted_gap_displacement
    (a := fun N => a (N+N₀)) (XN := fun N => XN (N+N₀)) hB hβ0 hκ hκ1 hρ hCl
    (fun N => hXN (N+N₀)) (fun N => hinit (N+N₀))
    (fun i => (hlim i).comp (tendsto_add_atTop_nat N₀)) hH hn Q
    (fun j i => hQ.mono (fun ω hω => hω j i))
    (fun i t ω => realGaps (fun z => Y z t ω) i)
    (hcomp.mono (fun ω hω N t _ => hω N t)) hcommon
  have hhead := ae_all_iff.mpr (fun N => (hXN N).ae_finite_two_sided_weighted_gap_bound hκ1.le H)
  filter_upwards [htail, hhead] with ω ht hh
  obtain ⟨A, hA, htailA⟩ := ht
  let S : Set (Time × ℤ) := {q | q.1 ≤ H ∧ q.2 ≠ 0}
  let f : ℕ → Time × ℤ → ℝ := fun N q => |(q.2 : ℝ)|^(κ-1)*
    |finiteGapDisplacement (a N).left (a N).right
      (fun i => realGaps (fun z => XN N z q.1 ω) i-realGaps (a N).positions i) q.2|
  have htail' : ∀ᶠ N in atTop, ∀ q ∈ S, f N q ≤ A := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    intro q hq
    have hc := htailA (N-N₀) q.1 hq.1 q.2 hq.2
    simpa only [Nat.sub_add_cancel hN] using hc
  have hhead' : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ S, f N q ≤ C := by
    intro N
    obtain ⟨C, hC, hc⟩ := hh N
    exact ⟨C, hC, fun q hq => hc q.1 hq.1 q.2 hq.2⟩
  obtain ⟨C, hC, hbound⟩ := finite_head_eventual_uniform_bound f S hhead' hA htail'
  refine ⟨C, hC, ?_⟩
  intro N t ht target htarget
  have htime : t ≤ H := ht.trans (by dsimp only [H]; exact_mod_cast Nat.le_succ r)
  exact hbound N (t,target) ⟨htime, htarget⟩

end
end InfiniteDyson
