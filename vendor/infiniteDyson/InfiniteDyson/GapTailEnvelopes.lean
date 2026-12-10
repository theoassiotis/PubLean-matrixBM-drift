module

public import InfiniteDyson.TsaiLowerEnvelope
public import Mathlib.Topology.Order.MonotoneConvergence





@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The unchanged active-gap convention, expressed as an integer interval. -/
theorem FiniteRow.hasGap_iff_mem_Ico (a : FiniteRow) (i : ℤ) :
    a.HasGap i ↔ i ∈ Finset.Ico a.left a.right := by
  simp only [FiniteRow.HasGap, FiniteRow.labels, Finset.mem_Icc, Finset.mem_Ico]
  omega

theorem FiniteRow.gap_ne_top_iff (a : FiniteRow) (i : ℤ) : a.gap i ≠ ⊤ ↔ a.HasGap i := by
  classical
  by_cases hi : a.HasGap i <;> simp [FiniteRow.gap, hi]

/-- Every finite extended gap is positive; formal gaps outside the row are `⊤`. -/
theorem FiniteRow.gap_pos (a : FiniteRow) (i : ℤ) : 0 < a.gap i := by
  classical
  by_cases hi : a.HasGap i
  · rw [FiniteRow.gap, ite_eq_left hi]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (a.ordered
      (Finset.mem_Icc.mp hi.1) (Finset.mem_Icc.mp hi.2) (by omega)))
  · rw [FiniteRow.gap, ite_eq_right hi]
    exact ENNReal.zero_lt_top

/-- The literal upper tail envelope in `[0,∞]`. -/
def supGaps (a : ℕ → FiniteRow) (N : ℕ) (i : ℤ) : ℝ≥0∞ :=
  ⨆ n : {n : ℕ // N ≤ n}, (a n.val).gap i

/-- A finite representation of the tail intersection of all active gap
supports. Its membership is independent of the first finite bounding row. -/
def supGapSupport (a : ℕ → FiniteRow) (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Ico (a N).left (a N).right).filter (fun i => ∀ n ≥ N, (a n).HasGap i)

theorem mem_supGapSupport_iff (a : ℕ → FiniteRow) (N : ℕ) (i : ℤ) :
    i ∈ supGapSupport a N ↔ ∀ n ≥ N, (a n).HasGap i := by
  classical
  simp only [supGapSupport, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨(FiniteRow.hasGap_iff_mem_Ico (a N) i).mp (h N le_rfl), h⟩⟩

theorem supGapSupport_mono (a : ℕ → FiniteRow) : Monotone (supGapSupport a) := by
  intro N M hNM i hi
  rw [mem_supGapSupport_iff] at hi ⊢
  exact fun n hn => hi n (hNM.trans hn)

theorem supGaps_antitone (a : ℕ → FiniteRow) (i : ℤ) : Antitone (fun N => supGaps a N i) := by
  intro N M hNM
  exact iSup_le (fun n => le_iSup_of_le ⟨n.val, hNM.trans n.property⟩ le_rfl)

theorem infGaps_monotone (a : ℕ → FiniteRow) (i : ℤ) : Monotone (fun N => infGaps a N i) := by
  intro N M hNM
  exact le_iInf (fun n => iInf_le_of_le ⟨n.val, hNM.trans n.property⟩ le_rfl)

/-- Under the actual uniform finite-gap cap, upper-envelope finiteness is
exactly membership in the tail-intersection support. -/
theorem supGaps_ne_top_iff {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (N : ℕ) (i : ℤ) :
    supGaps a N i ≠ ⊤ ↔ i ∈ supGapSupport a N := by
  constructor
  · intro hne
    rw [mem_supGapSupport_iff]
    intro n hn
    apply (FiniteRow.gap_ne_top_iff (a n) i).mp
    exact ne_top_of_le_ne_top hne (le_iSup (fun n : {n : ℕ // N ≤ n} => (a n.val).gap i) ⟨n, hn⟩)
  · intro hi
    have hh : supGaps a N i ≤ ENNReal.ofReal C := by
      apply iSup_le
      intro n
      have hni := (mem_supGapSupport_iff a N i).mp hi n.val n.property
      rw [FiniteRow.gap, ite_eq_left hni]
      exact ENNReal.ofReal_le_ofReal (hcap n.val i hni)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh

/-- The finite upper support is an interval, without requiring the finite
row supports themselves to be nested. -/
theorem supGapSupport_interval (a : ℕ → FiniteRow) (N : ℕ)
    {i j k : ℤ} (hi : i ∈ supGapSupport a N) (hj : j ∈ supGapSupport a N)
    (hik : i ≤ k) (hkj : k ≤ j) : k ∈ supGapSupport a N := by
  rw [mem_supGapSupport_iff] at hi hj ⊢
  intro n hn
  have hia := (FiniteRow.hasGap_iff_mem_Ico (a n) i).mp (hi n hn)
  have hja := (FiniteRow.hasGap_iff_mem_Ico (a n) j).mp (hj n hn)
  apply (FiniteRow.hasGap_iff_mem_Ico (a n) k).mpr
  simp only [Finset.mem_Ico] at hia hja ⊢
  omega

/-- Exact integer endpoints of every nonempty upper gap support. -/
theorem supGapSupport_eq_Ico (a : ℕ → FiniteRow) (N : ℕ) (h : (supGapSupport a N).Nonempty) :
    supGapSupport a N = Finset.Ico ((supGapSupport a N).min' h) ((supGapSupport a N).max' h+1) := by
  ext i
  constructor
  · intro hi
    exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hi, by have := Finset.le_max' _ _ hi; omega⟩
  · intro hi
    have hi' := Finset.mem_Ico.mp hi
    exact supGapSupport_interval a N (Finset.min'_mem _ _) (Finset.max'_mem _ _) hi'.1 (by omega)

/-- Padded coordinate convergence places every fixed gap in all sufficiently
late finite rows, and therefore in a sufficiently late upper support. -/
theorem eventually_mem_supGapSupport {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) (i : ℤ) :
    ∀ᶠ N in atTop, i ∈ supGapSupport a N := by
  have hh : ∀ᶠ n in atTop, (a n).HasGap i := by
    filter_upwards [eventually_mem_labels_of_padded_tendsto (hlim i),
      eventually_mem_labels_of_padded_tendsto (hlim (i+1))] with n hi hi1
    exact ⟨hi, hi1⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [mem_supGapSupport_iff]
  exact fun n hn => hN₀ n (hN.trans hn)

theorem eventually_supGapSupport_nonempty {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) :
    ∀ᶠ N in atTop, (supGapSupport a N).Nonempty :=
  (eventually_mem_supGapSupport hlim 0).mono (fun _ hN => ⟨0, hN⟩)

/-- The finite upper supports exhaust the full gap lattice. -/
theorem iUnion_supGapSupport {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) :
    (⋃ N : ℕ, (↑(supGapSupport a N) : Set ℤ)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro i
  obtain ⟨N, hN⟩ := (eventually_mem_supGapSupport hlim i).exists
  exact mem_iUnion.mpr ⟨N, hN⟩

/-- Tail suprema of a convergent extended-real sequence converge to its
same limit. This proof does not replace off-support `⊤` values by zero. -/
theorem tendsto_tail_iSup_ennreal {u : ℕ → ℝ≥0∞} {z : ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun N => ⨆ n : {n : ℕ // N ≤ n}, u n.val) atTop (𝓝 z) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [(tendsto_order.mp hu).1 b hb] with N hN
    exact hN.trans_le (le_iSup (fun n : {n : ℕ // N ≤ n} => u n.val) ⟨N, le_rfl⟩)
  · intro b hb
    obtain ⟨b', hzb', hb'b⟩ := exists_between hb
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.mp hu).2 b' hzb')
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact (iSup_le (fun n : {n : ℕ // N ≤ n} => (hN₀ n.val (hN.trans n.property)).le)).trans_lt hb'b



theorem finiteRow_gap_tendsto_of_padded_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) (i : ℤ) :
    Tendsto (fun N => (a N).gap i) atTop (𝓝 (ENNReal.ofReal (realGaps x i))) := by
  have hreal := (positions_tendsto_of_padded_tendsto (hlim (i+1))).sub
    (positions_tendsto_of_padded_tendsto (hlim i))
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  apply he.congr'
  filter_upwards [eventually_mem_labels_of_padded_tendsto (hlim i),
    eventually_mem_labels_of_padded_tendsto (hlim (i+1))] with N hi hi1
  rw [FiniteRow.gap, ite_eq_left (show (a N).HasGap i from ⟨hi, hi1⟩)]
  rfl

/-- Coordinatewise upper-envelope convergence in Lemma 8.11. -/
theorem supGaps_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) (i : ℤ) :
    Tendsto (fun N => supGaps a N i) atTop (𝓝 (ENNReal.ofReal (realGaps x i))) :=
  tendsto_tail_iSup_ennreal (finiteRow_gap_tendsto_of_padded_tendsto hlim i)

/-- Dual tail-infimum convergence, retaining the extended state space. -/
theorem tendsto_tail_iInf_ennreal {u : ℕ → ℝ≥0∞} {z : ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun N => ⨅ n : {n : ℕ // N ≤ n}, u n.val) atTop (𝓝 z) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨b', hbb', hb'z⟩ := exists_between hb
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.mp hu).1 b' hb'z)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact hbb'.trans_le (le_iInf (fun n : {n : ℕ // N ≤ n} => (hN₀ n.val (hN.trans n.property)).le))
  · intro b hb
    filter_upwards [(tendsto_order.mp hu).2 b hb] with N hN
    exact (iInf_le (fun n : {n : ℕ // N ≤ n} => u n.val) ⟨N, le_rfl⟩).trans_lt hN

/-- Coordinatewise lower-envelope convergence in Lemma 8.11. -/
theorem infGaps_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) (i : ℤ) :
    Tendsto (fun N => infGaps a N i) atTop (𝓝 (ENNReal.ofReal (realGaps x i))) :=
  tendsto_tail_iInf_ennreal (finiteRow_gap_tendsto_of_padded_tendsto hlim i)

/-- The upper envelope is positive on every coordinate. -/
theorem supGaps_pos (a : ℕ → FiniteRow) (N : ℕ) (i : ℤ) : 0 < supGaps a N i :=
  (FiniteRow.gap_pos (a N) i).trans_le (le_iSup (fun n : {n : ℕ // N ≤ n} => (a n.val).gap i) ⟨N, le_rfl⟩)

/-- Its real reconstruction has positive gaps exactly on the finite support. -/
theorem supGaps_toReal_pos {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    {N : ℕ} {i : ℤ} (hi : i ∈ supGapSupport a N) : 0 < (supGaps a N i).toReal :=
  ENNReal.toReal_pos (ne_of_gt (supGaps_pos a N i)) ((supGaps_ne_top_iff hcap N i).mpr hi)

/-- The primitive of the upper envelope is strictly ordered on the finite
particle interval reconstructed from any nonempty upper gap support. -/
theorem supGapPrimitive_strictMonoOn {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (N : ℕ) (h : (supGapSupport a N).Nonempty) :
    StrictMonoOn (gapPrimitive (fun i => (supGaps a N i).toReal))
      (Set.Icc ((supGapSupport a N).min' h) ((supGapSupport a N).max' h+1)) := by
  intro i hi j hj hij
  have hsum : 0 < ∑ k ∈ Finset.Ico i j, (supGaps a N k).toReal := by
    apply Finset.sum_pos
    · intro k hk
      apply supGaps_toReal_pos hcap
      rw [supGapSupport_eq_Ico a N h]
      have hk' := Finset.mem_Ico.mp hk
      exact Finset.mem_Ico.mpr ⟨hi.1.trans hk'.1, hk'.2.trans_le hj.2⟩
    · exact Finset.nonempty_Ico.mpr hij
  rw [← realGaps_gapPrimitive (fun k => (supGaps a N k).toReal), sum_realGaps_Ico _ hij.le] at hsum
  exact sub_pos.mp hsum

/-- Actual finite initial row realizing the upper tail envelope. An empty
upper gap support is represented by a single particle, whose extended gap
configuration is everywhere `⊤`. -/
def upperEnvelopeRow (a : ℕ → FiniteRow) (C : ℝ)
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (N : ℕ) : FiniteRow := by
  classical
  exact if h : (supGapSupport a N).Nonempty then
    { left := (supGapSupport a N).min' h
      right := (supGapSupport a N).max' h+1
      positions := gapPrimitive (fun i => (supGaps a N i).toReal)
      ordered := supGapPrimitive_strictMonoOn hcap N h }
  else
    { left := 0
      right := 0
      positions := gapPrimitive (fun i => (supGaps a N i).toReal)
      ordered := by intro i hi j hj hij; rcases hi with ⟨hi0, hi1⟩; rcases hj with ⟨hj0, hj1⟩; omega }

/-- The finite reconstruction has exactly the upper tail gap support. -/
theorem upperEnvelopeRow_hasGap_iff {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (N : ℕ) (i : ℤ) :
    (upperEnvelopeRow a C hcap N).HasGap i ↔ i ∈ supGapSupport a N := by
  classical
  by_cases h : (supGapSupport a N).Nonempty
  · rw [FiniteRow.hasGap_iff_mem_Ico]
    simp only [upperEnvelopeRow, dite_eq_left h]
    rw [← supGapSupport_eq_Ico a N h]
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    rw [FiniteRow.hasGap_iff_mem_Ico]
    simp only [upperEnvelopeRow, dite_eq_right h]
    simp only [hempty, Finset.Ico_self, Finset.notMem_empty]

/-- Literal realization of Definition 8.10's upper envelope, including
all formal infinite gaps outside the reconstructed finite row. -/
theorem upperEnvelopeRow_gap_eq_supGaps {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (N : ℕ) (i : ℤ) :
    (upperEnvelopeRow a C hcap N).gap i = supGaps a N i := by
  classical
  have hpositions : (upperEnvelopeRow a C hcap N).positions = gapPrimitive (fun j => (supGaps a N j).toReal) := by
    unfold upperEnvelopeRow
    split_ifs <;> rfl
  by_cases hi : i ∈ supGapSupport a N
  · have hgap := (upperEnvelopeRow_hasGap_iff hcap N i).mpr hi
    rw [FiniteRow.gap, ite_eq_left hgap]
    change ENNReal.ofReal (realGaps (upperEnvelopeRow a C hcap N).positions i) = _
    rw [hpositions, realGaps_gapPrimitive]
    exact ENNReal.ofReal_toReal ((supGaps_ne_top_iff hcap N i).mpr hi)
  · have hgap := mt (upperEnvelopeRow_hasGap_iff hcap N i).mp hi
    have htop : supGaps a N i = ⊤ := not_ne_iff.mp (mt (supGaps_ne_top_iff hcap N i).mp hi)
    rw [FiniteRow.gap, ite_eq_right hgap, htop]

/-- The finite upper row uses the literal real primitive on every label. -/
theorem upperEnvelopeRow_positions {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (N : ℕ) :
    (upperEnvelopeRow a C hcap N).positions = gapPrimitive (fun i => (supGaps a N i).toReal) := by
  classical
  unfold upperEnvelopeRow
  split_ifs <;> rfl

/-- Adjacent real gaps of the upper reconstruction, including zero real
values on its formal infinite-gap complement. -/
theorem upperEnvelopeRow_realGaps {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (N : ℕ) (i : ℤ) :
    realGaps (upperEnvelopeRow a C hcap N).positions i = (supGaps a N i).toReal := by
  rw [upperEnvelopeRow_positions, realGaps_gapPrimitive]

/-- Nonempty finite gap support determines the entire finite particle
support, so inclusion of such gap supports implies inclusion of labels. -/
theorem FiniteRow.labels_subset_of_gap_support_subset {a b : FiniteRow}
    (hne : ∃ i, a.HasGap i) (hsub : ∀ i, a.HasGap i → b.HasGap i) : a.labels ⊆ b.labels := by
  obtain ⟨j, hj⟩ := hne
  have hj' := (a.hasGap_iff_mem_Ico j).mp hj
  have hlt : a.left < a.right := (Finset.mem_Ico.mp hj').1.trans_lt (Finset.mem_Ico.mp hj').2
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  by_cases hir : i < a.right
  · exact (hsub i ((a.hasGap_iff_mem_Ico i).mpr (Finset.mem_Ico.mpr ⟨hi'.1, hir⟩))).1
  · have hg : a.HasGap (i-1) := by
      apply (a.hasGap_iff_mem_Ico (i-1)).mpr
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hh := (hsub (i-1) hg).2
    simpa only [sub_add_cancel] using hh

/-- The finite upper particle intervals are nested after their gap
supports become nonempty. -/
theorem upperEnvelopeRow_labels_mono {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    {N M : ℕ} (hNM : N ≤ M) (hne : (supGapSupport a N).Nonempty) :
    (upperEnvelopeRow a C hcap N).labels ⊆ (upperEnvelopeRow a C hcap M).labels := by
  apply FiniteRow.labels_subset_of_gap_support_subset
  · obtain ⟨i, hi⟩ := hne
    exact ⟨i, (upperEnvelopeRow_hasGap_iff hcap N i).mpr hi⟩
  · intro i hi
    apply (upperEnvelopeRow_hasGap_iff hcap M i).mpr
    exact supGapSupport_mono a hNM ((upperEnvelopeRow_hasGap_iff hcap N i).mp hi)

/-- Every finite upper row is contained in every later original row,
whenever the upper gap support is nonempty. -/
theorem upperEnvelopeRow_labels_subset_original {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    {N M : ℕ} (hNM : N ≤ M) (hne : (supGapSupport a N).Nonempty) :
    (upperEnvelopeRow a C hcap N).labels ⊆ (a M).labels := by
  apply FiniteRow.labels_subset_of_gap_support_subset
  · obtain ⟨i, hi⟩ := hne
    exact ⟨i, (upperEnvelopeRow_hasGap_iff hcap N i).mpr hi⟩
  · intro i hi
    exact (mem_supGapSupport_iff a N i).mp ((upperEnvelopeRow_hasGap_iff hcap N i).mp hi) M hNM

/-- Upper reconstructed real gaps decrease on their common finite support. -/
theorem upperEnvelopeRow_gap_mono {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    {N M : ℕ} (hNM : N ≤ M) {i : ℤ} (hi : i ∈ supGapSupport a N) :
    realGaps (upperEnvelopeRow a C hcap M).positions i ≤
      realGaps (upperEnvelopeRow a C hcap N).positions i := by
  rw [upperEnvelopeRow_realGaps, upperEnvelopeRow_realGaps]
  exact ENNReal.toReal_mono ((supGaps_ne_top_iff hcap N i).mpr hi) (supGaps_antitone a i hNM)

/-- Every later original real gap is below the finite upper envelope on
that envelope's support. -/
theorem original_gap_le_upperEnvelopeRow {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    {N M : ℕ} (hNM : N ≤ M) {i : ℤ} (hi : i ∈ supGapSupport a N) :
    realGaps (a M).positions i ≤ realGaps (upperEnvelopeRow a C hcap N).positions i := by
  have hgap := (mem_supGapSupport_iff a N i).mp hi M hNM
  have hle : (a M).gap i ≤ supGaps a N i := le_iSup (fun n : {n : ℕ // N ≤ n} => (a n.val).gap i) ⟨M, hNM⟩
  have hh := ENNReal.toReal_mono ((supGaps_ne_top_iff hcap N i).mpr hi) hle
  rw [FiniteRow.gap, ite_eq_left hgap, ENNReal.toReal_ofReal] at hh
  · rw [upperEnvelopeRow_realGaps]
    simpa only [realGaps] using! hh
  · exact (sub_pos.mpr ((a M).ordered (Finset.mem_Icc.mp hgap.1) (Finset.mem_Icc.mp hgap.2) (by omega))).le

/-- Real upper envelope gaps converge to the original positive limiting gaps. -/
theorem supGaps_toReal_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (i : ℤ) :
    Tendsto (fun N => (supGaps a N i).toReal) atTop (𝓝 (realGaps x i)) := by
  have hh := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (supGaps_tendsto hlim i)
  have hpos : 0 ≤ realGaps x i := (sub_pos.mpr (hx (show i < i+1 by omega))).le
  simpa only [Function.comp_def, ENNReal.toReal_ofReal hpos] using! hh

/-- Real lower envelope gaps converge to the same limiting gaps. -/
theorem infGaps_toReal_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (i : ℤ) :
    Tendsto (fun N => (infGaps a N i).toReal) atTop (𝓝 (realGaps x i)) := by
  have hh := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (infGaps_tendsto hlim i)
  have hpos : 0 ≤ realGaps x i := (sub_pos.mpr (hx (show i < i+1 by omega))).le
  simpa only [Function.comp_def, ENNReal.toReal_ofReal hpos] using! hh

/-- Gap primitives preserve coordinatewise convergence because each
coordinate uses a literal finite sum. -/
theorem gapPrimitive_tendsto {l : ℕ → ℤ → ℝ} {q : ℤ → ℝ}
    (hl : ∀ i, Tendsto (fun N => l N i) atTop (𝓝 (q i))) (i : ℤ) :
    Tendsto (fun N => gapPrimitive (l N) i) atTop (𝓝 (gapPrimitive q i)) := by
  by_cases hi : 0 ≤ i
  · simp only [gapPrimitive_of_nonneg _ hi]
    exact tendsto_finsetSum _ (fun j _ => hl j)
  · simp only [gapPrimitive_of_nonpos _ (le_of_not_ge hi)]
    exact (tendsto_finsetSum _ (fun j _ => hl j)).neg

/-- Telescoping fixes the common translation in the deterministic primitive. -/
theorem gapPrimitive_realGaps (x : ℤ → ℝ) (i : ℤ) : gapPrimitive (realGaps x) i = x i-x 0 := by
  by_cases hi : 0 ≤ i
  · rw [gapPrimitive_of_nonneg _ hi, sum_realGaps_Ico x hi]
  · rw [gapPrimitive_of_nonpos _ (le_of_not_ge hi), sum_realGaps_Ico x (le_of_not_ge hi)]
    ring

/-- The finite upper rows converge, up to their fixed zero anchoring, to
the limiting particle row. Their finite supports exhaust all labels. -/
theorem upperEnvelopeRow_positions_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (i : ℤ) :
    Tendsto (fun N => (upperEnvelopeRow a C hcap N).positions i) atTop (𝓝 (x i-x 0)) := by
  have hh := gapPrimitive_tendsto (supGaps_toReal_tendsto hlim hx) i
  simpa only [upperEnvelopeRow_positions, gapPrimitive_realGaps] using hh

end
end InfiniteDyson
