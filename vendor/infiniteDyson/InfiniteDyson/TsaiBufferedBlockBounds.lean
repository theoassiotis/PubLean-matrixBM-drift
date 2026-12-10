module

public import InfiniteDyson.TsaiBufferedBlockGeometry
public import Mathlib.Analysis.Real.Sqrt

/-! Deterministic block-event consequences in Assiotis–Li,
arXiv:2609.26386v1, Lemma 8.17, (8.42)–(8.45) and (8.47).
The scalar hypotheses are actual nonnegative block masses and Brownian
vertex bounds, so these lemmas apply directly on the common block event. -/

@[expose] public section
open Set
open scoped BigOperators
namespace InfiniteDyson
noncomputable section

/-- The two complete blocks covering the source fringe. -/
def bufferedFringeCoverSize {m : ℤ → ℤ} {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) : ℝ :=
  (integerGapBlock m (g.terminal-1)).card + (integerGapBlock m g.terminal).card

/-- Total size of the two source neighboring buffer blocks. -/
def bufferedNeighborSize {m : ℤ → ℤ} {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) : ℝ :=
  (integerGapBlock m (-1)).card + (integerGapBlock m g.cut).card

/-- A nonnegative field with per-block mass cap has the corresponding
fringe mass cap, including a terminal fragment clipped by a physical endpoint. -/
theorem BufferedCoreGeometry.fringe_mass_le {m : ℤ → ℤ} {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) {q : ℤ → ℝ} {C : ℝ}
    (hq : ∀ i, 0 ≤ q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ C*(integerGapBlock m b).card) :
    (∑ i ∈ bufferedBlockFringe m L U M, q i) ≤ C * bufferedFringeCoverSize g := by
  have hh := (g.fringe_sum_le q hq).trans (add_le_add (hblock (g.terminal-1)) (hblock g.terminal))
  convert! hh using 1
  simp only [bufferedFringeCoverSize]
  ring

/-- The pointwise gap comparison (8.27), a uniform initial-gap cap and
the actual per-block Bessel mass bounds imply the fringe displacement
estimate (8.42), before inserting the geometric cardinality cap. -/
theorem BufferedCoreGeometry.fringe_displacement_le {m : ℤ → ℤ} {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) {l q z : ℤ → ℝ} {Cl Cq : ℝ}
    (hq : ∀ i, 0 ≤ q i)
    (hl : ∀ i ∈ bufferedBlockFringe m L U M, 0 ≤ l i ∧ l i ≤ Cl)
    (hpoint : ∀ i ∈ bufferedBlockFringe m L U M, -l i ≤ z i-l i ∧ z i-l i ≤ q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ Cq*(integerGapBlock m b).card) :
    |∑ i ∈ bufferedBlockFringe m L U M, (z i-l i)| ≤
      Cl*(bufferedBlockFringe m L U M).card + Cq*bufferedFringeCoverSize g := by
  have habs : |∑ i ∈ bufferedBlockFringe m L U M, (z i-l i)| ≤
      ∑ i ∈ bufferedBlockFringe m L U M, (l i+q i) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hlo, hhi⟩ := hpoint i hi
    exact abs_le.mpr ⟨by linarith [hq i], by linarith [(hl i hi).1]⟩
  have hlmass : (∑ i ∈ bufferedBlockFringe m L U M, l i) ≤
      Cl*(bufferedBlockFringe m L U M).card := by
    calc
      _ ≤ ∑ _i ∈ bufferedBlockFringe m L U M, Cl := Finset.sum_le_sum (fun i hi => (hl i hi).2)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_add_distrib] at habs
  exact habs.trans (add_le_add hlmass (g.fringe_mass_le hq hblock))

/-- A per-block upper mass bound telescopes across any finite consecutive
collection of complete blocks. No endpoint fragments are discarded. -/
theorem complete_blocks_mass_upper {m : ℤ → ℤ} (hm : StrictMono m)
    {q : ℤ → ℝ} {C : ℝ}
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ C*(integerGapBlock m b).card)
    {a b : ℤ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico (m a) (m b), q i) ≤ C*((m b : ℝ)-m a) := by
  have hp (n : ℕ) : gapPrimitive q (m (a+n)) - gapPrimitive q (m a) ≤
      C*((m (a+n) : ℝ)-m a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let d := a+(n : ℤ)
      have hstep : m d ≤ m (d+1) := hm.monotone (by omega)
      have hc : ((integerGapBlock m d).card : ℝ) = (m (d+1) : ℝ)-m d := by
        exact_mod_cast (Int.card_Ico_of_le (m d) (m (d+1)) hstep)
      have hh := hblock d
      change intervalGapMass q (m d) (m (d+1)) ≤ _ at hh
      rw [intervalGapMass_eq_primitive_sub q hstep, hc] at hh
      have he : a+((n+1 : ℕ) : ℤ) = d+1 := by dsimp only [d]; omega
      rw [he]
      change gapPrimitive q (m d) - gapPrimitive q (m a) ≤ C*((m d : ℝ)-m a) at ih
      linarith
  have he : b = a+((b-a).toNat : ℤ) := by omega
  have hh := hp (b-a).toNat
  rw [← he] at hh
  change intervalGapMass q (m a) (m b) ≤ _
  rwa [intervalGapMass_eq_primitive_sub q (hm.monotone hab)]

/-- Either anchor interval has total scalar mass bounded by the complete
blocks from the left buffer through the right buffer. This is the exact
covering step in (8.47), including both possible terminal fragments. -/
theorem BufferedCoreGeometry.anchor_mass_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {q : ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hq : ∀ i, 0 ≤ q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ C*(integerGapBlock m b).card) :
    (∑ i ∈ Finset.Ico r s, q i) ≤ C*((M : ℝ)+bufferedNeighborSize g) := by
  have hsub : Finset.Ico r s ⊆ Finset.Ico (m (-1)) (m (g.cut+1)) :=
    Finset.Ico_subset_Ico hr.1 hs.2
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hq i)
  have hcover := complete_blocks_mass_upper hm hblock (show (-1 : ℤ) ≤ g.cut+1 by have := g.cut_nonneg; omega)
  have hleft : ((integerGapBlock m (-1)).card : ℝ) = -(m (-1) : ℝ) := by
    have hh := Int.card_Ico_of_le (m (-1)) (m (-1+1)) (hm.monotone (show (-1 : ℤ) ≤ -1+1 by omega))
    rw [show (-1 : ℤ)+1 = 0 by omega, hm0] at hh
    dsimp only [integerGapBlock]
    rw [show (-1 : ℤ)+1 = 0 by omega, hm0]
    have hh' : ((Finset.Ico (m (-1)) 0).card : ℤ) = -m (-1) := by simpa only [zero_sub] using hh
    exact_mod_cast hh'
  have hright : ((integerGapBlock m g.cut).card : ℝ) =
      (m (g.cut+1) : ℝ)-m g.cut := by
    exact_mod_cast Int.card_Ico_of_le (m g.cut) (m (g.cut+1)) (hm.monotone (show g.cut ≤ g.cut+1 by omega))
  have hlength : (m (g.cut+1) : ℝ)-m (-1) ≤ (M : ℝ)+bufferedNeighborSize g := by
    have he : (m g.cut : ℝ) ≤ M := by exact_mod_cast g.core_endpoint_le
    dsimp only [bufferedNeighborSize]
    rw [hleft, hright]
    linarith
  exact hsum.trans (hcover.trans (mul_le_mul_of_nonneg_left hlength hC))

/-- The actual block bound controls either anchor's nonnegative buffer mass. -/
theorem BufferedCoreGeometry.anchor_buffer_mass_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {q : ℤ → ℝ} {C : ℝ} (hq : ∀ i, 0 ≤ q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ C*(integerGapBlock m b).card) :
    (∑ i ∈ Finset.Ico r s \ bufferedBlockCore m L U M, q i) ≤ C*bufferedNeighborSize g := by
  have hh := (g.anchor_buffer_sum_le hm hm0 hd hr hs q hq).trans
    (add_le_add (hblock (-1)) (hblock g.cut))
  convert! hh using 1
  dsimp only [bufferedNeighborSize]
  ring

/-- At the beginning of a time window, `z≤Cl+q` and the whole-horizon
Bessel block cap control the upper anchor's gap buffer in (8.45). -/
theorem BufferedCoreGeometry.anchor_buffer_gap_mass_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {z q : ℤ → ℝ} {Cl Cq : ℝ} (hCl : 0 ≤ Cl) (hq : ∀ i, 0 ≤ q i)
    (hz : ∀ i ∈ Finset.Ico r s \ bufferedBlockCore m L U M, z i ≤ Cl+q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ Cq*(integerGapBlock m b).card) :
    (∑ i ∈ Finset.Ico r s \ bufferedBlockCore m L U M, z i) ≤ (Cl+Cq)*bufferedNeighborSize g := by
  have hc := (g.anchor_interval_geometry hm hm0 hd hr hs).2.2.2
  have hc' : ((Finset.Ico r s \ bufferedBlockCore m L U M).card : ℝ) ≤ bufferedNeighborSize g := by
    dsimp only [bufferedNeighborSize]
    exact_mod_cast hc
  have hmass := g.anchor_buffer_mass_le hm hm0 hd hr hs hq hblock
  have hs0 := Finset.sum_le_sum hz
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs0
  have hmul := mul_le_mul_of_nonneg_left hc' hCl
  nlinarith

/-- The two different error masses in (8.45) use short-window and
whole-horizon Bessel bounds, respectively. -/
theorem BufferedCoreGeometry.two_buffer_mass_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut)
    {rl sl ru su : ℤ}
    (hrl : rl ∈ Set.Icc (m (-1)) 0) (hsl : sl ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    (hru : ru ∈ Set.Icc (m (-1)) 0) (hsu : su ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {z qs qw : ℤ → ℝ} {Cl Cs Cw : ℝ} (hCl : 0 ≤ Cl)
    (hqs : ∀ i, 0 ≤ qs i) (hqw : ∀ i, 0 ≤ qw i)
    (hz : ∀ i ∈ Finset.Ico ru su \ bufferedBlockCore m L U M, z i ≤ Cl+qw i)
    (hshort : ∀ b, (∑ i ∈ integerGapBlock m b, qs i) ≤ Cs*(integerGapBlock m b).card)
    (hwhole : ∀ b, (∑ i ∈ integerGapBlock m b, qw i) ≤ Cw*(integerGapBlock m b).card) :
    (∑ i ∈ Finset.Ico rl sl \ bufferedBlockCore m L U M, qs i) +
      (∑ i ∈ Finset.Ico ru su \ bufferedBlockCore m L U M, z i) ≤
        (Cs+Cl+Cw)*bufferedNeighborSize g := by
  have hl := g.anchor_buffer_mass_le hm hm0 hd hrl hsl hqs hshort
  have hu := g.anchor_buffer_gap_mass_le hm hm0 hd hru hsu hCl hqw hz hwhole
  nlinarith

/-- The lower anchor's entire gap span in (8.47), obtained by covering all
intervening complete blocks and both terminal fragments. -/
theorem BufferedCoreGeometry.anchor_gap_span_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {z q : ℤ → ℝ} {Cl Cq : ℝ} (hCl : 0 ≤ Cl) (hCq : 0 ≤ Cq)
    (hq : ∀ i, 0 ≤ q i) (hz : ∀ i ∈ Finset.Ico r s, z i ≤ Cl+q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ Cq*(integerGapBlock m b).card) :
    (∑ i ∈ Finset.Ico r s, z i) ≤ (Cl+Cq)*((M : ℝ)+bufferedNeighborSize g) := by
  have hc := g.anchor_interval_card_real_le hm hm0 hd hr hs
  have hmass := g.anchor_mass_le hm hm0 hr hs hCq hq hblock
  have hs0 := Finset.sum_le_sum hz
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs0
  have hmul := mul_le_mul_of_nonneg_left hc hCl
  change ((Finset.Ico r s).card : ℝ) ≤ (M : ℝ)+bufferedNeighborSize g at hc
  nlinarith

/-- The two endpoint oscillations appearing literally in (8.39) and (8.44). -/
def blockEndpointOscillation (B : ℤ → Time → ℝ) (r s : ℤ) (u₀ u₁ : Time) : ℝ :=
  sSup ((fun u => |B r u-B r u₀|) '' Set.Icc u₀ u₁) +
    sSup ((fun u => |B s u-B s u₀|) '' Set.Icc u₀ u₁)

/-- Full-prefix vertex bounds control oscillations on every subwindow;
no supremum is replaced by a merely almost-everywhere representative. -/
theorem blockEndpointOscillation_le {B : ℤ → Time → ℝ} {V : ℤ → ℝ}
    {u₀ u₁ T : Time} (hu : u₀ ≤ u₁) (hT : u₁ ≤ T)
    (hB : ∀ i t, t ≤ T → |B i t| ≤ V i) (r s : ℤ) :
    blockEndpointOscillation B r s u₀ u₁ ≤ 2*(V r+V s) := by
  have hsup (i : ℤ) : sSup ((fun u => |B i u-B i u₀|) '' Set.Icc u₀ u₁) ≤ 2*V i := by
    apply csSup_le ((Set.nonempty_Icc.mpr hu).image _)
    rintro y ⟨u, hmem, rfl⟩
    have hh := (abs_sub (B i u) (B i u₀)).trans
      (add_le_add (hB i u (hmem.2.trans hT)) (hB i u₀ (hu.trans hT)))
    linarith
  dsimp only [blockEndpointOscillation]
  linarith [hsup r, hsup s]

/-- For every finite block, its Gaussian square-root scale is at most its
cardinality. The zero-cardinality case is included. -/
theorem sqrt_nat_le_nat (n : ℕ) : Real.sqrt (n : ℝ) ≤ n := by
  apply Real.sqrt_le_self_iff.mpr
  by_cases hn : n = 0
  · left; simp only [hn, Nat.cast_zero]
  · right; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)

/-- Each anchor endpoint belongs to a closed buffer vertex block. Thus
the actual Brownian vertex cap in (8.33d) controls its oscillation in (8.44). -/
theorem BufferedCoreGeometry.anchor_oscillation_le {m : ℤ → ℤ}
    (hm0 : m 0 = 0) {L U M : ℤ} (g : BufferedCoreGeometry m L U M)
    {r s : ℤ} (hr : r ∈ Set.Icc (m (-1)) 0)
    (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {B : ℤ → Time → ℝ} {V : ℤ → ℝ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    {u₀ u₁ T : Time} (hu : u₀ ≤ u₁) (hT : u₁ ≤ T)
    (hB : ∀ i t, t ≤ T → |B i t| ≤ V i)
    (hvertex : ∀ b i, i ∈ Finset.Icc (m b) (m (b+1)) →
      V i ≤ Cb * Real.sqrt ((integerGapBlock m b).card : ℝ)) :
    blockEndpointOscillation B r s u₀ u₁ ≤ 2*Cb*bufferedNeighborSize g := by
  have hl := hvertex (-1) r (Finset.mem_Icc.mpr (by
    simpa only [show (-1 : ℤ)+1 = 0 by omega, hm0, Set.mem_Icc] using hr))
  have hr' := hvertex g.cut s (Finset.mem_Icc.mpr hs)
  have hosc := blockEndpointOscillation_le hu hT hB r s
  have hsqrt : Real.sqrt ((integerGapBlock m (-1)).card : ℝ) +
      Real.sqrt ((integerGapBlock m g.cut).card : ℝ) ≤ bufferedNeighborSize g :=
    add_le_add (sqrt_nat_le_nat _) (sqrt_nat_le_nat _)
  have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2*Cb by positivity)
  nlinarith

/-- The summed endpoint oscillations of the two source anchor intervals,
with exactly the factor in (8.44) before the geometric size cap. -/
theorem BufferedCoreGeometry.two_anchor_oscillations_le {m : ℤ → ℤ}
    (hm0 : m 0 = 0) {L U M : ℤ} (g : BufferedCoreGeometry m L U M)
    {rl sl ru su : ℤ}
    (hrl : rl ∈ Set.Icc (m (-1)) 0) (hsl : sl ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    (hru : ru ∈ Set.Icc (m (-1)) 0) (hsu : su ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {B : ℤ → Time → ℝ} {V : ℤ → ℝ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    {u₀ u₁ T : Time} (hu : u₀ ≤ u₁) (hT : u₁ ≤ T)
    (hB : ∀ i t, t ≤ T → |B i t| ≤ V i)
    (hvertex : ∀ b i, i ∈ Finset.Icc (m b) (m (b+1)) →
      V i ≤ Cb * Real.sqrt ((integerGapBlock m b).card : ℝ)) :
    blockEndpointOscillation B rl sl u₀ u₁ + blockEndpointOscillation B ru su u₀ u₁ ≤
      4*Cb*bufferedNeighborSize g := by
  have hl := g.anchor_oscillation_le hm0 hrl hsl hCb hu hT hB hvertex
  have hr := g.anchor_oscillation_le hm0 hru hsu hCb hu hT hB hvertex
  linarith

/-- One fixed-partition constant controls the fringe itself, its complete
covering blocks and the two neighboring buffer blocks. This supplies all
cardinality factors needed in (8.42)–(8.45). -/
theorem exists_tsai_buffered_error_size_bound {θ a : ℝ} {k : ℕ}
    (hθ : 1 < θ) (ha : 0 < a) (hθa : θ*a = θ-1) (hk : 2 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ L U M : ℤ,
      ∀ g : BufferedCoreGeometry (tsaiBlockBoundary θ k) L U M,
        ((bufferedBlockFringe (tsaiBlockBoundary θ k) L U M).card : ℝ) ≤
          D*(1+|(M : ℝ)|^a) ∧
        bufferedFringeCoverSize g ≤ D*(1+|(M : ℝ)|^a) ∧
        bufferedNeighborSize g ≤ D*(1+|(M : ℝ)|^a) := by
  obtain ⟨D₀, hD₀, hsize⟩ := exists_tsai_buffered_geometry_size_bound hθ ha hθa hk
  obtain ⟨C, hC, hendpoint⟩ := exists_tsaiGapBlock_card_le_of_endpoint hθ ha hθa hk
  let R := (2 : ℝ)^(θ+2)
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨D₀+(1+R)*C, by positivity, ?_⟩
  intro L U M g
  let w := 1+|(M : ℝ)|^a
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  obtain ⟨hfringe, hneighbor⟩ := hsize L U M g
  have hterminal : ((tsaiGapBlock θ k g.terminal).card : ℝ) ≤ C*w :=
    hendpoint g.terminal M ⟨g.terminal_left, g.terminal_right.le⟩
  have hprev : ((tsaiGapBlock θ k (g.terminal-1)).card : ℝ) ≤
      R*(tsaiGapBlock θ k g.terminal).card := by
    simpa only [sub_add_cancel, R] using! (tsaiGapBlock_card_adjacent hθ hk (g.terminal-1)).2
  have hmul := mul_le_mul_of_nonneg_left hterminal hR.le
  have htail : bufferedFringeCoverSize g ≤ (1+R)*C*w := by
    dsimp only [bufferedFringeCoverSize]
    change ((tsaiGapBlock θ k (g.terminal-1)).card : ℝ) + (tsaiGapBlock θ k g.terminal).card ≤ _
    nlinarith
  have hmore : D₀*w ≤ (D₀+(1+R)*C)*w := by nlinarith [mul_nonneg (show 0 ≤ (1+R)*C by positivity) hw]
  have hmore' : (1+R)*C*w ≤ (D₀+(1+R)*C)*w := by nlinarith [mul_nonneg hD₀.le hw]
  exact ⟨hfringe.trans hmore, htail.trans hmore', hneighbor.trans hmore⟩

/-- Sublinear powers on nonnegative integer endpoints are bounded by the
linear scale. This is the only growth conversion needed for (8.47). -/
theorem integer_sublinear_weight_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {M : ℤ} (hM : 0 ≤ M) : 1+|(M : ℝ)|^a ≤ 1+(M : ℝ) := by
  rw [abs_of_nonneg (by exact_mod_cast hM)]
  by_cases hzero : M = 0
  · simp only [hzero, Int.cast_zero, Real.zero_rpow ha.ne', add_zero, le_refl]
  · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show (1 : ℤ) ≤ M by omega)
    linarith [Real.rpow_le_self_of_one_le hM1 ha1]

/-- A geometric sublinear buffer cap gives the linear total-span estimate
used after (8.47), with all dependence on the finite row removed. -/
theorem BufferedCoreGeometry.anchor_gap_span_linear_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {z q : ℤ → ℝ} {Cl Cq D a : ℝ} (hCl : 0 ≤ Cl) (hCq : 0 ≤ Cq)
    (ha : 0 < a) (ha1 : a ≤ 1) (hD : 0 ≤ D)
    (hsize : bufferedNeighborSize g ≤ D*(1+|(M : ℝ)|^a))
    (hq : ∀ i, 0 ≤ q i) (hz : ∀ i ∈ Finset.Ico r s, z i ≤ Cl+q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ Cq*(integerGapBlock m b).card) :
    (∑ i ∈ Finset.Ico r s, z i) ≤ (Cl+Cq)*(1+D)*(1+(M : ℝ)) := by
  have hspan := g.anchor_gap_span_le hm hm0 hd hr hs hCl hCq hq hz hblock
  have hweight := integer_sublinear_weight_le ha ha1
    (g.core_endpoint_nonneg.trans g.core_endpoint_le)
  have hsize' := hsize.trans (mul_le_mul_of_nonneg_left hweight hD)
  have hlength : (M : ℝ)+bufferedNeighborSize g ≤ (1+D)*(1+(M : ℝ)) := by linarith
  convert! hspan.trans (mul_le_mul_of_nonneg_left hlength (add_nonneg hCl hCq)) using 1
  ring

/-- The final sublinear fringe estimate (8.42), once the two geometric
cardinality caps are inserted. All constants are independent of the finite row. -/
theorem BufferedCoreGeometry.fringe_displacement_polynomial_le {m : ℤ → ℤ} {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) {l q z : ℤ → ℝ} {Cl Cq D a : ℝ}
    (hCl : 0 ≤ Cl) (hCq : 0 ≤ Cq) (hq : ∀ i, 0 ≤ q i)
    (hl : ∀ i ∈ bufferedBlockFringe m L U M, 0 ≤ l i ∧ l i ≤ Cl)
    (hpoint : ∀ i ∈ bufferedBlockFringe m L U M, -l i ≤ z i-l i ∧ z i-l i ≤ q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ Cq*(integerGapBlock m b).card)
    (hfringe : ((bufferedBlockFringe m L U M).card : ℝ) ≤ D*(1+|(M : ℝ)|^a))
    (hcover : bufferedFringeCoverSize g ≤ D*(1+|(M : ℝ)|^a)) :
    |∑ i ∈ bufferedBlockFringe m L U M, (z i-l i)| ≤ (Cl+Cq)*D*(1+|(M : ℝ)|^a) := by
  have hh := g.fringe_displacement_le hq hl hpoint hblock
  have hlmul := mul_le_mul_of_nonneg_left hfringe hCl
  have hqmul := mul_le_mul_of_nonneg_left hcover hCq
  nlinarith

/-- The final total buffer-cardinality estimate (8.43), accepting the
closed endpoint inclusions shared by both source anchor selections. -/
theorem BufferedCoreGeometry.two_anchor_buffer_card_real_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {rl sl ru su : ℤ}
    (hrl : rl ∈ Set.Icc (m (-1)) 0) (hsl : sl ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    (hru : ru ∈ Set.Icc (m (-1)) 0) (hsu : su ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    {D a : ℝ} (hsize : bufferedNeighborSize g ≤ D*(1+|(M : ℝ)|^a)) :
    ((Finset.Ico rl sl \ bufferedBlockCore m L U M).card : ℝ) +
      (Finset.Ico ru su \ bufferedBlockCore m L U M).card ≤ 2*D*(1+|(M : ℝ)|^a) := by
  have hl := (g.anchor_interval_geometry hm hm0 hd hrl hsl).2.2.2
  have hu := (g.anchor_interval_geometry hm hm0 hd hru hsu).2.2.2
  have hl' : ((Finset.Ico rl sl \ bufferedBlockCore m L U M).card : ℝ) ≤ bufferedNeighborSize g := by
    dsimp only [bufferedNeighborSize]
    exact_mod_cast hl
  have hu' : ((Finset.Ico ru su \ bufferedBlockCore m L U M).card : ℝ) ≤ bufferedNeighborSize g := by
    dsimp only [bufferedNeighborSize]
    exact_mod_cast hu
  linarith

end
end InfiniteDyson
