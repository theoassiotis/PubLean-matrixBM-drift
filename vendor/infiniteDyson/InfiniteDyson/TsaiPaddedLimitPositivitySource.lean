module

public import InfiniteDyson.TsaiPaddedLimitPositivityWindow

/-! Source Proposition 5.6 compact positivity from the backward Bessel cap,
its spatial density bound, and actual positive finite damped systems.
The stochastic Bessel comparison and the cap's spatial law are explicit
inputs, rather than an assumption that the limiting gaps are positive. -/

@[expose] public section
open Set Filter
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Backward displacement passes to the monotone gap infimum separately
at the two times. No continuity of the limiting gap path is used. -/
theorem tsaiGapArrayLimit_backward_cap
    {Q : ℕ → ℤ → Time → ℝ}
    (hQp : ∀ n i t, 0 < Q n i t)
    (hanti : ∀ i t, Antitone (fun n => Q n i t))
    {s T : Time} {A : ℤ → ℝ}
    (hback : ∀ n i t, t ∈ Icc s T → Q n i T - Q n i t ≤ A i) :
    ∀ i t, t ∈ Icc s T →
      tsaiGapArrayLimit Q i T - tsaiGapArrayLimit Q i t ≤ A i := by
  intro i t ht
  exact le_of_tendsto
    ((tendsto_tsaiGapArrayLimit hQp hanti i T).sub
      (tendsto_tsaiGapArrayLimit hQp hanti i t))
    (Eventually.of_forall (fun n => hback n i t ht))

/-- Exact deterministic content of Tsai (5.13)--(5.16) on a short compact
prefix: an endpoint density `ρ`, a backward-cap density `q<ρ`, and finite
damped Dyson barriers force a strictly positive infimum at each fixed gap.
The limit is not assumed continuous or positive away from the initial time. -/
theorem tsaiGapArrayLimit_compact_lower_of_backward_cap
    {Q Z : ℕ → ℤ → Time → ℝ} {β ρQ ρZ ρ q : ℝ}
    (hβ : 0 ≤ β) (hρQ : 0 < ρQ) (hρZ : 0 < ρZ) (hqρ : q < ρ)
    (hQc : ∀ n i, Continuous (Q n i)) (hQp : ∀ n i t, 0 < Q n i t)
    (hZc : ∀ n i, Continuous (Z n i)) (hZp : ∀ n i t, 0 < Z n i t)
    (hQD : ∀ n, UniformGapLowerDensity ρQ (fun t i => Q n i t))
    (hZD : ∀ n, UniformGapLowerDensity ρZ (fun t i => Z n i t))
    (hQZ : ∀ n i t, Q n i t ≤ Z n i t)
    (hanti : ∀ i t, Antitone (fun n => Q n i t))
    {W : ℤ → Time → ℝ}
    (hEq : ∀ n i, ∀ t : Time, Q n i t = Q n i 0 + W i t - W i 0 +
      β * ∫ r in (0:ℝ)..(t:ℝ),
        (Q n i r.toNNReal)⁻¹ - tsaiGapCompression i (Q n i r.toNNReal)
          (fun j => Z n j r.toNNReal))
    (hFinite : TsaiFiniteDampedBarrierFamily β W)
    (T : Time) (A : ℤ → ℝ)
    (hback : ∀ n i t, t ≤ T → Q n i T - Q n i t ≤ A i)
    (hendpoint : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ρ ≤ gapAverage (fun i => tsaiGapArrayLimit Q i T) 1 m)
    (hcap : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 → gapAverage A 1 m ≤ q)
    (hstart : ∀ i, 0 < tsaiGapArrayLimit Q i 0) :
    ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ tsaiGapArrayLimit Q i t := by
  let L := tsaiGapArrayLimit Q
  let ell := fun i => gapPrefixInf (L i) 0 T
  have hL0 (i : ℤ) (t : Time) : 0 ≤ L i t :=
    le_ciInf (fun n => (hQp n i t).le)
  have hLQ (n : ℕ) (i : ℤ) (t : Time) : L i t ≤ Q n i t := by
    apply ciInf_le
    exact ⟨0, by rintro y ⟨m,rfl⟩; exact (hQp m i t).le⟩
  have hbackL := tsaiGapArrayLimit_backward_cap hQp hanti (s := 0)
    (fun n i t ht => hback n i t ht.2)
  have hmean : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ρ-q ≤ gapAverage ell 1 m :=
    tsai_prefixInf_eventual_gapAverage_lower (show (0:Time) ≤ T from zero_le) hbackL hendpoint hcap
  let c := (ρ-q)/2
  have hc : 0 < c := half_pos (sub_pos.mpr hqρ)
  have hcρ : c < ρ-q := by dsimp [c]; linarith
  intro i
  obtain ⟨l, hli, hl⟩ := exists_tsai_left_anchor_of_eventual_gapAverage ell hcρ hmean i
  obtain ⟨u, hiu, hu⟩ := exists_tsai_right_anchor_of_eventual_gapAverage ell hcρ hmean (i+1)
  have hlu : l < u := by omega
  have hi : i ∈ Finset.Ico l u := Finset.mem_Ico.mpr ⟨hli, by omega⟩
  obtain ⟨ε,hε,hbound⟩ := tsaiGapArrayLimit_compact_lower_of_directed_anchors
    hβ hρQ hρZ hc hQc hQp hZc hZp hQD hZD hQZ hEq hFinite hlu T
    (fun n j t ht => (tsai_prefixInf_le_of_nonneg (hL0 j) ⟨zero_le,ht⟩).trans (hLQ n j t))
    hl hu (fun j _ => hstart j)
  exact ⟨ε,hε,fun t ht => hbound i hi t ht⟩

end
end InfiniteDyson
