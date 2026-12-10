module
public import MatrixBMDrift.AppendixAGlobalLyapunov
public import MatrixBMDrift.AppendixAGlobalInteriorCharts

/-! # Compact coercivity of the physical Appendix-A Lyapunov function -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open scoped BigOperators Topology NNReal ENNReal
set_option maxHeartbeats 1000000
namespace MatrixBMDrift

/-- A scalar physical-potential sublevel stays in a compact positive interval. -/
theorem DiffusionFamily.IsAdmissible.appendixScalarPotential_sublevel_bounded
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {rate : ℝ} (hr : 0 ≤ rate)
    (hYW : YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction rate))) (C : ℝ) :
    ∃ l u : ℝ, 0 < l ∧ l < 1 ∧ 1 < u ∧
      ∀ z, 0 < z → appendixScalarPotential D rate z ≤ C → l ≤ z ∧ z ≤ u := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion isOpen_Ioi ordConnected_Ioi
    (show (1 : ℝ) ∈ Ioi 0 by norm_num)
  have R := hD.1.wideDrift_regularOn (hD.2 _ hr) hr hI
  obtain ⟨hlo, hup⟩ := hD.appendixScalarPotential_tendsto hI hentrance hr hYW E
  obtain ⟨N, hN⟩ := ((hlo.eventually_gt_atTop C).and (hup.eventually_gt_atTop C)).exists
  have hli : E.lower N ∈ Ioi (0 : ℝ) := E.inside N
    ⟨le_rfl, ((E.lower_initial N).trans (E.upper_initial N)).le⟩
  have hui : E.upper N ∈ Ioi (0 : ℝ) := E.inside N
    ⟨((E.lower_initial N).trans (E.upper_initial N)).le, le_rfl⟩
  refine ⟨E.lower N, E.upper N, hli, E.lower_initial N, E.upper_initial N, ?_⟩
  intro z hz hC
  have hnonneg : 0 ≤ appendixScalarPotential D rate z :=
    R.fellerPotential_nonneg (by norm_num) zero_lt_one (by norm_num) hz
  constructor
  · by_contra! hzl
    have he : ENNReal.ofReal (appendixScalarPotential D rate (E.lower N)) ≤
        ENNReal.ofReal (appendixScalarPotential D rate z) := by
      unfold appendixScalarPotential
      rw [R.ofReal_fellerPotential_lower_eq (by norm_num) zero_lt_one (by norm_num)
        hli (E.lower_initial N).le,
        R.ofReal_fellerPotential_lower_eq (by norm_num) zero_lt_one (by norm_num)
        hz (hzl.trans (E.lower_initial N)).le]
      exact lintegral_mono_set (fun _ h => ⟨hzl.trans h.1, h.2⟩)
    exact (not_le_of_gt hN.1) ((ENNReal.ofReal_le_ofReal_iff hnonneg).mp he |>.trans hC)
  · by_contra! huz
    have he : ENNReal.ofReal (appendixScalarPotential D rate (E.upper N)) ≤
        ENNReal.ofReal (appendixScalarPotential D rate z) := by
      unfold appendixScalarPotential
      rw [R.ofReal_fellerPotential_upper_eq (by norm_num) zero_lt_one (by norm_num)
        hui (E.upper_initial N).le,
        R.ofReal_fellerPotential_upper_eq (by norm_num) zero_lt_one (by norm_num)
        hz ((E.upper_initial N).trans huz).le]
      exact lintegral_mono_set (fun _ h => ⟨h.1, h.2.trans huz.le⟩)
    exact (not_le_of_gt hN.2) ((ENNReal.ofReal_le_ofReal_iff hnonneg).mp he |>.trans hC)

/-- Every compact subset of the physical chamber lies in an eventual chart interior. -/
theorem appendixCompactChart_eventually_contains_compact {n : ℕ} {K : Set (Row n)}
    (hK : IsCompact K) (hKC : K ⊆ positiveChamber n) :
    ∃ N : ℕ, ∀ k ≥ N, K ⊆ interior (appendixCompactChart n k) := by
  have hcover : K ⊆ ⋃ k, interior (appendixCompactChart n k) := by
    intro x hx
    obtain ⟨k, hk⟩ := (eventually_mem_appendixCompactChart x (hKC hx)).exists
    exact mem_iUnion.mpr ⟨k+1, appendixCompactChart_subset_interior (Nat.lt_succ_self k) hk⟩
  obtain ⟨N, hN⟩ := hK.elim_directed_cover
    (fun k => interior (appendixCompactChart n k)) (fun _ => isOpen_interior) hcover
    (fun i j => ⟨max i j, interior_mono (monotone_appendixCompactChart n (le_max_left _ _)),
      interior_mono (monotone_appendixCompactChart n (le_max_right _ _))⟩)
  exact ⟨N, fun k hk => hN.trans (interior_mono (monotone_appendixCompactChart n hk))⟩

/-- A physical Lyapunov sublevel is contained in an actual compact subset of
 the strict chamber. The determinant inequality excludes every collision face. -/
theorem DiffusionFamily.IsAdmissible.appendixLyapunov_sublevel_compact_superset
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))) (C : ℝ) :
    ∃ K : Set (Row n), IsCompact K ∧ K ⊆ positiveChamber n ∧
      {x | x ∈ positiveChamber n ∧ appendixLyapunov D rate x ≤ C} ⊆ K := by
  classical
  choose l u hl hl1 hu1 hbound using
    (fun i => hD.appendixScalarPotential_sublevel_bounded hI hentrance (hr i) (hYW i) C)
  let B : Set (Row n) := Icc l u
  have hBc : IsCompact B := isCompact_Icc
  have hBI : ∀ y ∈ B, ∀ i, y i ∈ D.interval := by
    intro y hy i
    rw [hI]
    exact (hl i).trans_le (hy.1 i)
  let H := determinantH D.eigenfunction rate
  let W := appendixProductWeight D.eigenfunction rate
  have hH : ContinuousOn H B := by
    intro y hy
    exact (determinantH_contDiffAt D.eigenfunction rate y (fun i j =>
      ((hD.2 _ (hr i)).eigenfunction_contDiffOn (hr i)).contDiffAt
        (D.isOpen_interval.mem_nhds (hBI y hy j)))).continuousAt.continuousWithinAt
  have hW : ContinuousOn W B := fun y hy =>
    (hD.appendix_product_contDiffAt rate y hr (hBI y hy)).continuousAt.continuousWithinAt
  have hmon : IsClosed {y : Row n | Monotone y} := by
    have hm := isClosed_iInter (fun i : Fin n => isClosed_iInter (fun j : Fin n =>
      isClosed_iInter (fun _h : i ≤ j => isClosed_le
        (continuous_apply i : Continuous (fun y : Row n => y i))
        (continuous_apply j : Continuous (fun y : Row n => y j)))))
    convert hm using 1
    ext y
    simp only [mem_ofPred_eq, mem_iInter, Monotone]
  let K : Set (Row n) := {y ∈ B | W y ≤ C * H y} ∩ {y | Monotone y}
  have hKc : IsCompact K := hBc.of_isClosed_subset
    ((hBc.isClosed.isClosed_le hW (continuousOn_const.mul hH)).inter hmon)
    (fun _ hy => hy.1.1)
  have hKC : K ⊆ positiveChamber n := by
    intro y hy
    have hWy : 0 < W y := Finset.prod_pos (fun i _ =>
      (hD.2 _ (hr i)).2.2.1 _ (hBI y hy.1.1 i))
    have hHne : H y ≠ 0 := by
      intro he
      have hh := hy.1.2
      rw [he, mul_zero] at hh
      exact (not_le_of_gt hWy) hh
    refine ⟨fun i => (hl i).trans_le (hy.1.1.1 i), hy.2.strictMono_of_injective ?_⟩
    intro i j hij
    by_contra hne
    apply hHne
    exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])
  refine ⟨K, hKc, hKC, ?_⟩
  intro x hx
  have hxO : x ∈ orderedIn D.interval n := by
    exact ⟨fun i => hI ▸ hx.1.1 i, hx.1.2⟩
  have hbounds := hD.appendixLyapunov_bounds hAO hI rate x horder hr hxO
  have hxB : x ∈ B := by
    constructor
    · intro i
      exact (hbound i (x i) (hx.1.1 i) ((hbounds.2 i).trans hx.2)).1
    · intro i
      exact (hbound i (x i) (hx.1.1 i) ((hbounds.2 i).trans hx.2)).2
  have hHx : 0 < H x := determinantH_pos hI hD.1 (hD.2 0 le_rfl) hentrance
    horder hr (fun i => hD.2 _ (hr i)) hx.1
  have hratio : W x / H x ≤ C := hbounds.1.2.trans hx.2
  exact ⟨⟨hxB, (div_le_iff₀ hHx).mp hratio⟩, hx.1.2.monotone⟩

/-- The physical potential diverges uniformly at genuine compact-chart exits. -/
theorem DiffusionFamily.IsAdmissible.appendixLyapunov_coercive
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))) (C : ℝ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ y ∈ positiveChamber n,
      y ∉ interior (appendixCompactChart n k) → C ≤ appendixLyapunov D rate y := by
  obtain ⟨K, hKc, hKC, hsub⟩ :=
    hD.appendixLyapunov_sublevel_compact_superset hAO hI hentrance rate horder hr hYW C
  obtain ⟨N, hN⟩ := appendixCompactChart_eventually_contains_compact hKc hKC
  refine ⟨N, fun k hk y hy hout => ?_⟩
  by_contra! hlt
  exact hout (hN k hk (hsub ⟨hy, hlt.le⟩))

end MatrixBMDrift
