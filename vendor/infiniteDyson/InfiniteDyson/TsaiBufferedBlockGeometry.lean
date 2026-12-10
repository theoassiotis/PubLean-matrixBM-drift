module

public import InfiniteDyson.TsaiBlockDensity
public import Mathlib.Order.Int.LeastGreatest

/-! Exact clipped core, fringe and anchor-buffer geometry in Assiotis–Li,
arXiv:2609.26386v1, Lemma 8.17, Steps 4–5, (8.40)–(8.45).
Integer gap labels represent the half-integers `i+1/2`; consequently the
active finite gap interval is `Ico L U` for the particle row `Icc L U`. -/

@[expose] public section
open Set
open scoped BigOperators
namespace InfiniteDyson
noncomputable section

/-- A block for a strictly increasing integer boundary sequence. -/
def integerGapBlock (m : ℤ → ℤ) (b : ℤ) : Finset ℤ := Finset.Ico (m b) (m (b+1))

/-- The source core: the union of complete target blocks whose two
neighboring blocks are fully contained in the finite active gap interval.
The inequalities record exactly those three whole-block inclusions. -/
def bufferedBlockCore (m : ℤ → ℤ) (L U M : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Ico 0 M).filter fun i => ∃ b : ℤ,
    0 ≤ m b ∧ m (b+1) ≤ M ∧ L ≤ m (b-1) ∧ m (b+2) ≤ U ∧
      i ∈ integerGapBlock m b

/-- The remaining target gap labels, including physical-boundary clipping. -/
def bufferedBlockFringe (m : ℤ → ℤ) (L U M : ℤ) : Finset ℤ :=
  Finset.Ico 0 M \ bufferedBlockCore m L U M

/-- Every nonnegative label lies in a unique half-open partition block. -/
theorem exists_integerGapBlock_index {m : ℤ → ℤ} (hm : StrictMono m)
    {r : ℤ} (hr : m 0 ≤ r) :
    ∃ n : ℤ, 0 ≤ n ∧ m n ≤ r ∧ r < m (n+1) := by
  have hlinear (z : ℤ) (hz : 0 ≤ z) : m 0 + z ≤ m z := by
    lift z to ℕ using hz
    induction z with
    | zero => simp
    | succ n ih =>
      have hh := hm (show (n : ℤ) < ((n+1 : ℕ) : ℤ) by omega)
      push_cast at hh ⊢
      omega
  have hb : ∃ b : ℤ, ∀ z, m z ≤ r → z ≤ b := by
    refine ⟨max 0 (r - m 0), ?_⟩
    intro z hz
    by_cases hz0 : 0 ≤ z
    · have hh := hlinear z hz0
      omega
    · omega
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd hb ⟨0, hr⟩
  refine ⟨n, hmax 0 hr, hn, ?_⟩
  by_contra hbad
  have hh := hmax (n+1) (le_of_not_gt hbad)
  omega

/-- Endpoint inequalities in the core definition are exactly complete
block and neighboring-block containment; no partially present block enters. -/
theorem bufferedBlockCore_mem_iff {m : ℤ → ℤ} (hm : StrictMono m)
    (L U M i : ℤ) :
    i ∈ bufferedBlockCore m L U M ↔ i ∈ Finset.Ico 0 M ∧ ∃ b : ℤ,
      integerGapBlock m b ⊆ Finset.Ico 0 M ∧
      integerGapBlock m (b-1) ⊆ Finset.Ico L U ∧
      integerGapBlock m (b+1) ⊆ Finset.Ico L U ∧ i ∈ integerGapBlock m b := by
  simp only [bufferedBlockCore, Finset.mem_filter]
  constructor
  · rintro ⟨hi, b, hb0, hbM, hbL, hbU, hbi⟩
    have hprev := hm (show b-1 < b by omega)
    have hnext := hm (show b+1 < b+2 by omega)
    refine ⟨hi, b, ?_, ?_, ?_, hbi⟩
    · exact Finset.Ico_subset_Ico hb0 hbM
    · unfold integerGapBlock
      have hmb : m b ≤ U := (hm.monotone (show b ≤ b+2 by omega)).trans hbU
      rw [sub_add_cancel]
      exact Finset.Ico_subset_Ico hbL hmb
    · unfold integerGapBlock
      have hmb : L ≤ m (b+1) := hbL.trans (hm.monotone (by omega))
      rw [show b+1+1 = b+2 by omega]
      exact Finset.Ico_subset_Ico hmb hbU
  · rintro ⟨hi, b, hb, hp, hn, hbi⟩
    have hb' := (Finset.Ico_subset_Ico_iff (hm (show b < b+1 by omega))).mp hb
    have hp' := (Finset.Ico_subset_Ico_iff (hm (show b-1 < b-1+1 by omega))).mp hp
    have hn' := (Finset.Ico_subset_Ico_iff (hm (show b+1 < b+1+1 by omega))).mp hn
    exact ⟨hi, b, hb'.1, hb'.2, hp'.1, by simpa only [show b+1+1 = b+2 by omega] using hn'.2, hbi⟩

/-- Exact core endpoint for a positive target clipped inside `Ico L U`.
Only the last complete block can fail the right-neighbor requirement. -/
theorem bufferedBlockCore_eq_interval {m : ℤ → ℤ} (hm : StrictMono m)
    (hm0 : m 0 = 0) {L U M n : ℤ} (hL : L ≤ m (-1))
    (hMU : M ≤ U) (hn : 0 ≤ n) (hnM : m n ≤ M) (hMn : M < m (n+1)) :
    let d := if m (n+1) ≤ U then n else max (n-1) 0
    bufferedBlockCore m L U M = Finset.Ico 0 (m d) := by
  classical
  dsimp only
  let d := if m (n+1) ≤ U then n else max (n-1) 0
  change bufferedBlockCore m L U M = Finset.Ico 0 (m d)
  have hd0 : 0 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hdn : d ≤ n := by dsimp [d]; split_ifs <;> omega
  have hmd0 : 0 ≤ m d := hm0 ▸ hm.monotone hd0
  have hmdM : m d ≤ M := (hm.monotone hdn).trans hnM
  have hidx (b : ℤ) :
      (0 ≤ m b ∧ m (b+1) ≤ M ∧ L ≤ m (b-1) ∧ m (b+2) ≤ U) ↔
        0 ≤ b ∧ b < d := by
    have hb0 : 0 ≤ m b ↔ 0 ≤ b := by simpa only [hm0] using (hm.le_iff_le (a := 0) (b := b))
    have hbM : m (b+1) ≤ M ↔ b+1 ≤ n := by
      constructor
      · intro hh
        by_contra hh'
        have hle := hm.monotone (show n+1 ≤ b+1 by omega)
        omega
      · exact fun hh => (hm.monotone hh).trans hnM
    rw [hb0, hbM]
    by_cases hlast : m (n+1) ≤ U
    · have hd : d = n := by simp [d, hlast]
      rw [hd]
      constructor
      · rintro ⟨hb, hbn, _, _⟩; omega
      · rintro ⟨hb, hbn⟩
        exact ⟨hb, by omega, hL.trans (hm.monotone (by omega)),
          (hm.monotone (by omega)).trans hlast⟩
    · have hd : d = max (n-1) 0 := by simp [d, hlast]
      rw [hd]
      constructor
      · rintro ⟨hb, hbn, _, hbU⟩
        have hnot : b+2 ≤ n := by
          by_contra hh
          have hle := hm.monotone (show n+1 ≤ b+2 by omega)
          exact hlast (hle.trans hbU)
        omega
      · rintro ⟨hb, hbn⟩
        have hle : b+2 ≤ n := by omega
        exact ⟨hb, by omega, hL.trans (hm.monotone (by omega)),
          (hm.monotone hle).trans (hnM.trans hMU)⟩
  ext i
  simp only [bufferedBlockCore, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hi, b, hb0, hbM, hbL, hbU, hbi⟩
    have hb := (hidx b).mp ⟨hb0, hbM, hbL, hbU⟩
    have hbi' := Finset.mem_Ico.mp hbi
    exact ⟨hi.1, hbi'.2.trans_le (hm.monotone (by omega))⟩
  · intro hi
    obtain ⟨b, hb0, hbi, hib⟩ := exists_integerGapBlock_index hm (by omega : m 0 ≤ i)
    have hbd : b < d := by
      by_contra hh
      have hle := hm.monotone (le_of_not_gt hh)
      omega
    obtain ⟨hb0', hbM, hbL, hbU⟩ := (hidx b).mpr ⟨hb0, hbd⟩
    exact ⟨⟨hi.1, hi.2.trans_le hmdM⟩, b, hb0', hbM, hbL, hbU,
      Finset.mem_Ico.mpr ⟨hbi, hib⟩⟩

/-- Concrete finite geometry of the source core and its two possible
terminal fringe blocks. `cut` is the first block after the core. -/
structure BufferedCoreGeometry (m : ℤ → ℤ) (L U M : ℤ) where
  terminal : ℤ
  cut : ℤ
  terminal_nonneg : 0 ≤ terminal
  terminal_left : m terminal ≤ M
  terminal_right : M < m (terminal+1)
  cut_nonneg : 0 ≤ cut
  cut_le_terminal : cut ≤ terminal
  terminal_sub_one_le_cut : terminal-1 ≤ cut
  core_eq : bufferedBlockCore m L U M = Finset.Ico 0 (m cut)
  core_endpoint_nonneg : 0 ≤ m cut
  core_endpoint_le : m cut ≤ M
  fringe_eq : bufferedBlockFringe m L U M = Finset.Ico (m cut) M
  fringe_subset : bufferedBlockFringe m L U M ⊆
    integerGapBlock m (terminal-1) ∪ integerGapBlock m terminal
  left_buffer_active : integerGapBlock m (-1) ⊆ Finset.Ico L U
  right_buffer_active : 0 < cut → integerGapBlock m cut ⊆ Finset.Ico L U

/-- The complete source core is always an interval, and its fringe is
covered by at most the last complete block and terminal partial block.
The right physical endpoint is used only through `M≤U`, so clipping never
introduces an interaction outside the active row. -/
theorem exists_bufferedCoreGeometry {m : ℤ → ℤ} (hm : StrictMono m)
    (hm0 : m 0 = 0) {L U M : ℤ} (hL : L ≤ m (-1)) (hM0 : 0 ≤ M) (hMU : M ≤ U) :
    Nonempty (BufferedCoreGeometry m L U M) := by
  classical
  obtain ⟨n, hn, hnM, hMn⟩ := exists_integerGapBlock_index hm (by omega : m 0 ≤ M)
  let d := if m (n+1) ≤ U then n else max (n-1) 0
  have hd0 : 0 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hdn : d ≤ n := by dsimp [d]; split_ifs <;> omega
  have hnd : n-1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hmd0 : 0 ≤ m d := hm0 ▸ hm.monotone hd0
  have hmdM : m d ≤ M := (hm.monotone hdn).trans hnM
  have hcore : bufferedBlockCore m L U M = Finset.Ico 0 (m d) :=
    bufferedBlockCore_eq_interval hm hm0 hL hMU hn hnM hMn
  have hfringe : bufferedBlockFringe m L U M = Finset.Ico (m d) M := by
    ext i
    simp only [bufferedBlockFringe, hcore, Finset.mem_sdiff, Finset.mem_Ico]
    omega
  refine ⟨⟨n, d, hn, hnM, hMn, hd0, hdn, hnd, hcore, hmd0, hmdM, hfringe, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [hfringe, Finset.mem_Ico] at hi
    have hlo := hm.monotone hnd
    apply Finset.mem_union.mpr
    by_cases hin : i < m n
    · left
      apply Finset.mem_Ico.mpr
      constructor
      · exact hlo.trans hi.1
      · simpa only [sub_add_cancel] using hin
    · right
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt hin, hi.2.trans hMn⟩
  · unfold integerGapBlock
    rw [show (-1 : ℤ)+1 = 0 by omega, hm0]
    exact Finset.Ico_subset_Ico hL (hM0.trans hMU)
  · intro hdpos
    have hright : m (d+1) ≤ U := by
      by_cases hlast : m (n+1) ≤ U
      · simpa only [d, ite_eq_left hlast] using hlast
      · have hd : d = n-1 := by dsimp [d]; rw [ite_eq_right hlast]; omega
        rw [hd, sub_add_cancel]
        exact hnM.trans hMU
    exact Finset.Ico_subset_Ico (hL.trans (hm.monotone (by omega : (-1 : ℤ) ≤ d))) hright

/-- Either source anchor interval contains the exact core, stays in the
active row, and adds gap labels only from the two neighboring buffer blocks.
The closed endpoint hypotheses accept both the plus and minus selections
in (8.35), including their opposite half-open endpoint conventions. -/
theorem BufferedCoreGeometry.anchor_interval_geometry {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1))) :
    bufferedBlockCore m L U M ⊆ Finset.Ico r s ∧
    Finset.Ico r s ⊆ Finset.Ico L U ∧
    Finset.Ico r s \ bufferedBlockCore m L U M ⊆
      integerGapBlock m (-1) ∪ integerGapBlock m g.cut ∧
    (Finset.Ico r s \ bufferedBlockCore m L U M).card ≤
      (integerGapBlock m (-1)).card + (integerGapBlock m g.cut).card := by
  have hcore : bufferedBlockCore m L U M ⊆ Finset.Ico r s := by
    rw [g.core_eq]
    exact Finset.Ico_subset_Ico hr.2 hs.1
  have hleft := (Finset.Ico_subset_Ico_iff (hm (show (-1 : ℤ) < -1+1 by omega))).mp g.left_buffer_active
  have hright := (Finset.Ico_subset_Ico_iff (hm (show g.cut < g.cut+1 by omega))).mp
    (g.right_buffer_active hd)
  have hactive : Finset.Ico r s ⊆ Finset.Ico L U :=
    Finset.Ico_subset_Ico (hleft.1.trans hr.1) (hs.2.trans hright.2)
  have hbuffer : Finset.Ico r s \ bufferedBlockCore m L U M ⊆
      integerGapBlock m (-1) ∪ integerGapBlock m g.cut := by
    intro i hi
    rw [Finset.mem_sdiff, g.core_eq, Finset.mem_Ico, Finset.mem_Ico] at hi
    apply Finset.mem_union.mpr
    by_cases hi0 : i < 0
    · left
      apply Finset.mem_Ico.mpr
      simpa only [show (-1 : ℤ)+1 = 0 by omega, hm0] using
        (show m (-1) ≤ i ∧ i < 0 from ⟨hr.1.trans hi.1.1, hi0⟩)
    · right
      exact Finset.mem_Ico.mpr ⟨by omega, hi.1.2.trans_le hs.2⟩
  exact ⟨hcore, hactive, hbuffer, (Finset.card_le_card hbuffer).trans (Finset.card_union_le _ _)⟩

/-- The two source intervals in (8.43)–(8.45), with the exact plus/minus
anchor conventions, have total buffer cardinality at most twice the sum
of the sizes of the neighboring blocks. -/
theorem BufferedCoreGeometry.two_anchor_intervals {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut)
    {leftPlus leftMinus rightPlus rightMinus : ℤ}
    (hlp : leftPlus ∈ Finset.Ico (m (-1)) 0)
    (hlm : leftMinus ∈ Finset.Ioc (m (-1)) 0)
    (hrp : rightPlus ∈ Finset.Ico (m g.cut) (m (g.cut+1)))
    (hrm : rightMinus ∈ Finset.Ioc (m g.cut) (m (g.cut+1))) :
    bufferedBlockCore m L U M ⊆ Finset.Ico leftMinus rightPlus ∧
    bufferedBlockCore m L U M ⊆ Finset.Ico leftPlus rightMinus ∧
    Finset.Ico leftMinus rightPlus ⊆ Finset.Ico L U ∧
    Finset.Ico leftPlus rightMinus ⊆ Finset.Ico L U ∧
    (Finset.Ico leftMinus rightPlus \ bufferedBlockCore m L U M).card +
      (Finset.Ico leftPlus rightMinus \ bufferedBlockCore m L U M).card ≤
        2 * ((integerGapBlock m (-1)).card + (integerGapBlock m g.cut).card) := by
  obtain ⟨hcl, hal, hbl, hnl⟩ := g.anchor_interval_geometry hm hm0 hd
    (show leftMinus ∈ Set.Icc (m (-1)) 0 from
      ⟨(Finset.mem_Ioc.mp hlm).1.le, (Finset.mem_Ioc.mp hlm).2⟩)
    (show rightPlus ∈ Set.Icc (m g.cut) (m (g.cut+1)) from
      ⟨(Finset.mem_Ico.mp hrp).1, (Finset.mem_Ico.mp hrp).2.le⟩)
  obtain ⟨hcu, hau, hbu, hnu⟩ := g.anchor_interval_geometry hm hm0 hd
    (show leftPlus ∈ Set.Icc (m (-1)) 0 from
      ⟨(Finset.mem_Ico.mp hlp).1, (Finset.mem_Ico.mp hlp).2.le⟩)
    (show rightMinus ∈ Set.Icc (m g.cut) (m (g.cut+1)) from
      ⟨(Finset.mem_Ioc.mp hrm).1.le, (Finset.mem_Ioc.mp hrm).2⟩)
  exact ⟨hcl, hcu, hal, hau, by omega⟩

/-- Uniform sublinear cardinality caps for the exact fringe and the two
neighboring buffer blocks in (8.41) and (8.43). The exponent `a=1−κ`
satisfies `θ*a=θ−1`; the constant depends only on the fixed partition. -/
theorem exists_tsai_buffered_geometry_size_bound {θ a : ℝ} {k : ℕ}
    (hθ : 1 < θ) (ha : 0 < a) (hθa : θ*a = θ-1) (hk : 2 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ L U M : ℤ,
      ∀ g : BufferedCoreGeometry (tsaiBlockBoundary θ k) L U M,
        ((bufferedBlockFringe (tsaiBlockBoundary θ k) L U M).card : ℝ) ≤
          D * (1 + |(M : ℝ)|^a) ∧
        ((tsaiGapBlock θ k (-1)).card : ℝ) + (tsaiGapBlock θ k g.cut).card ≤
          D * (1 + |(M : ℝ)|^a) := by
  obtain ⟨C, hCpos, hC⟩ := exists_tsaiGapBlock_card_le_of_endpoint hθ ha hθa hk
  let R := (2 : ℝ)^(θ+2)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨(2+R)*C, mul_pos (by positivity) hCpos, ?_⟩
  intro L U M g
  let w := 1 + |(M : ℝ)|^a
  have hw : 1 ≤ w := by dsimp [w]; linarith [Real.rpow_nonneg (abs_nonneg (M : ℝ)) a]
  have hN : ((tsaiGapBlock θ k g.terminal).card : ℝ) ≤ C*w :=
    hC g.terminal M ⟨g.terminal_left, g.terminal_right.le⟩
  have hN0 : 0 ≤ ((tsaiGapBlock θ k g.terminal).card : ℝ) := Nat.cast_nonneg _
  have hp : ((tsaiGapBlock θ k (g.terminal-1)).card : ℝ) ≤
      R * (tsaiGapBlock θ k g.terminal).card := by
    have hh := (tsaiGapBlock_card_adjacent hθ hk (g.terminal-1)).2
    simpa only [sub_add_cancel, R] using! hh
  have hprev : ((tsaiGapBlock θ k (g.terminal-1)).card : ℝ) ≤ R*(C*w) :=
    hp.trans (mul_le_mul_of_nonneg_left hN hR.le)
  have hcut : ((tsaiGapBlock θ k g.cut).card : ℝ) ≤ (1+R)*(C*w) := by
    have hd : g.cut = g.terminal ∨ g.cut = g.terminal-1 := by
      have := g.cut_le_terminal
      have := g.terminal_sub_one_le_cut
      omega
    rcases hd with hd | hd
    · rw [hd]
      nlinarith [mul_nonneg hR.le (show 0 ≤ C*w by positivity)]
    · rw [hd]
      nlinarith [show 0 ≤ C*w by positivity]
  have hzero := tsaiBlockBoundary_zero hθ k
  have hm := tsaiBlockBoundary_strictMono hθ hk
  have hcentral : ((tsaiGapBlock θ k (-1)).card : ℝ) ≤ C := by
    have hh := hC (-1) 0 ⟨by simpa only [hzero] using hm.monotone (show (-1 : ℤ) ≤ 0 by omega),
      by simp only [show (-1 : ℤ)+1 = 0 by omega, hzero]; exact le_rfl⟩
    simpa only [Int.cast_zero, abs_zero, Real.zero_rpow ha.ne', add_zero, mul_one] using! hh
  have hcentral' : ((tsaiGapBlock θ k (-1)).card : ℝ) ≤ C*w :=
    hcentral.trans (le_mul_of_one_le_right hCpos.le hw)
  have hfringe : ((bufferedBlockFringe (tsaiBlockBoundary θ k) L U M).card : ℝ) ≤
      ((tsaiGapBlock θ k (g.terminal-1)).card : ℝ) + (tsaiGapBlock θ k g.terminal).card := by
    have hh := (Finset.card_le_card g.fringe_subset).trans (Finset.card_union_le _ _)
    exact_mod_cast hh
  constructor
  · change _ ≤ (2+R)*C*w
    nlinarith [show 0 ≤ C*w by positivity]
  · change _ ≤ (2+R)*C*w
    nlinarith

/-- Anchor intervals have length at most the target length plus the two
buffer block sizes, the finite geometric input to (8.46) and (8.47). -/
theorem BufferedCoreGeometry.anchor_interval_card_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1))) :
    (Finset.Ico r s).card ≤ M.toNat +
      ((integerGapBlock m (-1)).card + (integerGapBlock m g.cut).card) := by
  obtain ⟨hcore, _, _, hbuffer⟩ := g.anchor_interval_geometry hm hm0 hd hr hs
  have ht : bufferedBlockCore m L U M ⊆ Finset.Ico 0 M := by
    rw [g.core_eq]
    exact Finset.Ico_subset_Ico le_rfl g.core_endpoint_le
  have hc := Finset.card_le_card ht
  rw [Int.card_Ico, sub_zero] at hc
  have he := Finset.card_sdiff_add_card_eq_card hcore
  omega

/-- The clipped positive target `min m U` is exactly the source target and
lies in the finite active row when its left central neighbor is present. -/
theorem clipped_positive_target_subset {m : ℤ → ℤ} (hm : StrictMono m)
    (hm0 : m 0 = 0) {L U target : ℤ} (hL : L ≤ m (-1)) :
    Finset.Ico 0 (min target U) ⊆ Finset.Ico L U := by
  have hL0 : L ≤ 0 := by
    have hh := hm.monotone (show (-1 : ℤ) ≤ 0 by omega)
    omega
  exact Finset.Ico_subset_Ico hL0 (min_le_right _ _)

/-- Source-ready positive clipped geometry, with one deterministic constant
for every finite row and target. This includes the case in which the target
is the right physical endpoint; its cut block and unbuffered predecessor
are retained in the fringe rather than extended outside the row. -/
theorem exists_tsai_clipped_buffered_geometry {θ a : ℝ} {k : ℕ}
    (hθ : 1 < θ) (ha : 0 < a) (hθa : θ*a = θ-1) (hk : 2 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ L U target : ℤ,
      L ≤ tsaiBlockBoundary θ k (-1) → 0 < min target U →
      ∃ g : BufferedCoreGeometry (tsaiBlockBoundary θ k) L U (min target U),
        ((bufferedBlockFringe (tsaiBlockBoundary θ k) L U (min target U)).card : ℝ) ≤
          D * (1 + |((min target U : ℤ) : ℝ)|^a) ∧
        ((tsaiGapBlock θ k (-1)).card : ℝ) + (tsaiGapBlock θ k g.cut).card ≤
          D * (1 + |((min target U : ℤ) : ℝ)|^a) := by
  obtain ⟨D, hD, hsize⟩ := exists_tsai_buffered_geometry_size_bound hθ ha hθa hk
  refine ⟨D, hD, ?_⟩
  intro L U target hL hpos
  obtain ⟨g⟩ := exists_bufferedCoreGeometry (tsaiBlockBoundary_strictMono hθ hk)
    (tsaiBlockBoundary_zero hθ k) hL hpos.le (min_le_right target U)
  exact ⟨g, hsize L U (min target U) g⟩

/-- When the clipped positive target is nonpositive, its core and fringe
are both empty, as required before (8.41). -/
theorem buffered_geometry_empty_of_nonpos (m : ℤ → ℤ) (L U : ℤ) {M : ℤ} (hM : M ≤ 0) :
    bufferedBlockCore m L U M = ∅ ∧ bufferedBlockFringe m L U M = ∅ := by
  have ht : Finset.Ico 0 M = ∅ := by ext i; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
  simp only [bufferedBlockCore, bufferedBlockFringe, ht, Finset.filter_empty, Finset.sdiff_self, and_self]

/-- Fringe mass is bounded by its two covering block masses for any
nonnegative field. This is the finite sum input in (8.42). -/
theorem BufferedCoreGeometry.fringe_sum_le {m : ℤ → ℤ}
    {L U M : ℤ} (g : BufferedCoreGeometry m L U M)
    (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ bufferedBlockFringe m L U M, f i ≤
      (∑ i ∈ integerGapBlock m (g.terminal-1), f i) +
        ∑ i ∈ integerGapBlock m g.terminal, f i := by
  have hd : Disjoint (integerGapBlock m (g.terminal-1)) (integerGapBlock m g.terminal) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ico.mp hj
    rw [sub_add_cancel] at hi'
    omega
  have hh := Finset.sum_le_sum_of_subset_of_nonneg g.fringe_subset (fun i _ _ => hf i)
  rw [Finset.sum_union hd] at hh
  exact hh

/-- A nonnegative sum on either anchor buffer is bounded by the mass of
the two neighboring blocks, the finite sum input in (8.45). -/
theorem BufferedCoreGeometry.anchor_buffer_sum_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1)))
    (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ Finset.Ico r s \ bufferedBlockCore m L U M, f i ≤
      (∑ i ∈ integerGapBlock m (-1), f i) + ∑ i ∈ integerGapBlock m g.cut, f i := by
  obtain ⟨_, _, hsub, _⟩ := g.anchor_interval_geometry hm hm0 hd hr hs
  have hdis : Disjoint (integerGapBlock m (-1)) (integerGapBlock m g.cut) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ico.mp hj
    rw [show (-1 : ℤ)+1 = 0 by omega, hm0] at hi'
    have hmd0 := g.core_endpoint_nonneg
    omega
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)
  rw [Finset.sum_union hdis] at hh
  exact hh

/-- The source's nonempty-core case is exactly a positive cut block index. -/
theorem BufferedCoreGeometry.core_nonempty_iff {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) :
    (bufferedBlockCore m L U M).Nonempty ↔ 0 < g.cut := by
  rw [g.core_eq, Finset.nonempty_Ico]
  simpa only [hm0] using (hm.lt_iff_lt (a := 0) (b := g.cut))

/-- The real-valued anchor length bound in the form used in (8.46)–(8.47). -/
theorem BufferedCoreGeometry.anchor_interval_card_real_le {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1))) :
    ((Finset.Ico r s).card : ℝ) ≤ (M : ℝ) +
      (((integerGapBlock m (-1)).card : ℝ) + (integerGapBlock m g.cut).card) := by
  have hh := g.anchor_interval_card_le hm hm0 hd hr hs
  have hM0 : 0 ≤ M := g.core_endpoint_nonneg.trans g.core_endpoint_le
  have hcast : (M.toNat : ℝ) = (M : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hM0)
  have hh' : ((Finset.Ico r s).card : ℝ) ≤ (M.toNat : ℝ) +
      (((integerGapBlock m (-1)).card : ℝ) + (integerGapBlock m g.cut).card) := by
    exact_mod_cast hh
  rwa [hcast] at hh'

end
end InfiniteDyson
