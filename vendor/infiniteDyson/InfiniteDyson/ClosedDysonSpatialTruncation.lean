module

public import InfiniteDyson.FiniteDysonContinuousVersion

/-! Exact reindexing between the paper's closed spatial restrictions and the
parameter-level open spatial truncations. Boundary atoms are retained. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal BigOperators Topology Classical
namespace InfiniteDyson

/-- Local finiteness of the integer-valued configuration leaves a gap directly
outside every closed symmetric cutoff, even when both boundary points are atoms. -/
theorem Configuration.exists_openCutoff_eq_closed (ξ : Configuration) (L : ℝ)
    (_hL : 0 ≤ L) :
    ∃ L' : ℝ, L < L' ∧ L' ≤ L + 1 ∧
      ξ.mass.restrict {x : ℝ | |x| < L'} = ξ.mass.restrict (Icc (-L) L) := by
  let B : Set ℝ := Icc (-(L + 1)) (L + 1)
  let γ := ξ.restrict B measurableSet_Icc
  have hγ := ξ.restrict_fibre (A := B) measurableSet_Icc (Metric.isBounded_Icc _ _)
  obtain ⟨X, _hXB, _, hRep⟩ := γ.exists_finset_sum_smul_dirac_of_inside
    measurableSet_Icc hγ.1 hγ.2
  let D : Finset ℝ := insert 1 ((X.filter (fun x => L < |x|)).image (fun x => |x| - L))
  have hDn : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := D.min' hDn
  have hε : 0 < ε := by
    change 0 < D.min' hDn
    rcases Finset.mem_insert.mp (D.min'_mem hDn) with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
      rw [← hxe]
      exact sub_pos.mpr (Finset.mem_filter.mp hx).2
  have hεone : ε ≤ 1 := D.min'_le 1 (Finset.mem_insert_self _ _)
  have hgap (x : ℝ) (hx : x ∈ X) (hxl : L < |x|) : ε ≤ |x| - L :=
    D.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, hxl⟩, rfl⟩))
  let L' := L + ε / 2
  have hLL' : L < L' := by dsimp [L']; linarith
  have hL'one : L' ≤ L + 1 := by dsimp [L']; linarith
  have hEq (x : ℝ) (hx : x ∈ X) : (|x| < L') ↔ |x| ≤ L := by
    constructor
    · intro hlt
      by_contra hn
      have hg := hgap x hx (lt_of_not_ge hn)
      dsimp [L'] at hlt
      linarith
    · exact fun hxL => hxL.trans_lt hLL'
  have hAX : ∀ᵐ x ∂γ.mass, x ∈ X := Measure.ae_mem_finset_iff.mpr hRep
  have hsets : {x : ℝ | |x| < L'} =ᵐ[γ.mass] Icc (-L) L := by
    filter_upwards [hAX] with x hx
    exact propext ((hEq x hx).trans abs_le)
  have hopenB : {x : ℝ | |x| < L'} ⊆ B := by
    intro x hx
    exact abs_le.mp ((le_of_lt hx).trans hL'one)
  have hclosedB : Icc (-L) L ⊆ B := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨L', hLL', hL'one, ?_⟩
  calc
    _ = γ.mass.restrict {x : ℝ | |x| < L'} :=
      (Measure.restrict_restrict_of_subset hopenB).symm
    _ = γ.mass.restrict (Icc (-L) L) := Measure.restrict_congr_set hsets
    _ = _ := Measure.restrict_restrict_of_subset hclosedB

/-- Every closed source truncation is exactly one of the open parameter
truncations, at a radius at most one larger; its linear parameter is unchanged
and its defect is zero. -/
theorem ExtendedInitial.exists_spatialTruncate_closed {b : ℝ}
    (u : ExtendedInitial b) (hb : 0 < b) (L : ℝ) (hL : b < L) :
    ∃ L' : ℝ, L < L' ∧ L' ≤ L + 1 ∧
      (u.spatialTruncate L').rootMeasure = u.rootMeasure.restrict (Icc (-L) L) ∧
      (u.spatialTruncate L').gamma1 = u.gamma1 ∧ (u.spatialTruncate L').gamma2 = 0 := by
  obtain ⟨L', hLL', hL'one, hEq⟩ := u.rootConfiguration.exists_openCutoff_eq_closed L (hb.trans hL).le
  rw [ExtendedInitial.rootConfiguration_mass] at hEq
  exact ⟨L', hLL', hL'one,
    (u.rootMeasure_spatialTruncate hb (hL.trans hLL')).trans hEq, rfl,
    u.spatialTruncate_gamma2 L'⟩

/-- A radius immediately outside the closed cutoff, chosen with no roots in
between; the displacement is at most one. -/
def ExtendedInitial.closedSpatialCutoff {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) : ℝ :=
  (u.exists_spatialTruncate_closed hb L hL).choose

theorem ExtendedInitial.closedSpatialCutoff_gt {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) : L < u.closedSpatialCutoff hb L hL :=
  (u.exists_spatialTruncate_closed hb L hL).choose_spec.1

theorem ExtendedInitial.closedSpatialCutoff_le_add_one {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) : u.closedSpatialCutoff hb L hL ≤ L + 1 :=
  (u.exists_spatialTruncate_closed hb L hL).choose_spec.2.1

/-- Exact zero-defect source data for the paper's closed restriction [-L,L]. -/
def ExtendedInitial.closedSpatialTruncate {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) : ExtendedInitial b :=
  u.spatialTruncate (u.closedSpatialCutoff hb L hL)

theorem ExtendedInitial.closedSpatialTruncate_rootMeasure {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) :
    (u.closedSpatialTruncate hb L hL).rootMeasure = u.rootMeasure.restrict (Icc (-L) L) :=
  (u.exists_spatialTruncate_closed hb L hL).choose_spec.2.2.1

@[simp] theorem ExtendedInitial.closedSpatialTruncate_gamma1 {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) :
    (u.closedSpatialTruncate hb L hL).gamma1 = u.gamma1 := rfl

@[simp] theorem ExtendedInitial.closedSpatialTruncate_gamma2 {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) :
    (u.closedSpatialTruncate hb L hL).gamma2 = 0 :=
  u.spatialTruncate_gamma2 _

theorem ExtendedInitial.closedSpatialTruncate_isEmbedding {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) :
    (u.closedSpatialTruncate hb L hL).IsEmbedding
      (u.rootMeasure.restrict (Icc (-L) L)) u.gamma1 :=
  ⟨u.closedSpatialTruncate_rootMeasure hb L hL, rfl,
    u.closedSpatialTruncate_gamma2 hb L hL⟩

theorem ExtendedInitial.closedSpatialTruncate_rootConfiguration {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) :
    (u.closedSpatialTruncate hb L hL).rootConfiguration =
      u.rootConfiguration.restrict (Icc (-L) L) measurableSet_Icc := by
  apply Configuration.ext_mass
  rw [ExtendedInitial.rootConfiguration_mass, u.closedSpatialTruncate_rootMeasure hb L hL]
  rfl

theorem ExtendedInitial.closedSpatialTruncate_finite_rootMeasure {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℝ) (hL : b < L) :
    IsFiniteMeasure (u.closedSpatialTruncate hb L hL).rootMeasure := by
  have : IsFiniteMeasureOnCompacts u.rootMeasure := u.rootMeasure_isFiniteMeasureOnCompacts
  rw [u.closedSpatialTruncate_rootMeasure hb L hL]
  exact ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

/-- Reindexing the cutoff preserves divergence of every original radius sequence. -/
theorem ExtendedInitial.closedSpatialCutoff_tendsto {b : ℝ} (u : ExtendedInitial b)
    (hb : 0 < b) (L : ℕ → ℝ) (hL : ∀ n, b < L n) (hlim : Tendsto L atTop atTop) :
    Tendsto (fun n => u.closedSpatialCutoff hb (L n) (hL n)) atTop atTop := by
  exact tendsto_atTop_mono (fun n => (u.closedSpatialCutoff_gt hb (L n) (hL n)).le) hlim

end InfiniteDyson
