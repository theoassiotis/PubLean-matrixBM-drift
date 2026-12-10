module

public import InfiniteDyson.RelaxationEmpiricalMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

/-!
Compact-interval empirical-root integration in Assiotis–Li,
arXiv:2609.26386v1, Lemma 7.5, proof at HTML lines 2410–2412.
This module isolates the weak compact-interval step and its compact-parameter
finite-net upgrade; no saddle identification is assumed.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical
namespace InfiniteDyson

private def compactRootMesh (δ R : ℝ) (N : ℕ) : ℝ := (R-δ)/(N+1)
private def compactRootEdge (δ R : ℝ) (N k : ℕ) : ℝ := δ + compactRootMesh δ R N * k
private def compactRootCell (δ R : ℝ) (N : ℕ) (k : Fin (N+1)) : Set ℝ :=
  Ioc (compactRootEdge δ R N k.val) (compactRootEdge δ R N (k.val+1))

private theorem compactRootMesh_pos {δ R : ℝ} (h : δ < R) (N : ℕ) :
    0 < compactRootMesh δ R N := div_pos (sub_pos.mpr h) (by positivity)

private theorem compactRootEdge_mem {δ R : ℝ} (h : δ < R) (N k : ℕ) (hk : k ≤ N+1) :
    compactRootEdge δ R N k ∈ Icc δ R := by
  have hh := (compactRootMesh_pos h N).le
  have hmul : compactRootMesh δ R N * (N+1 : ℕ) = R-δ := by
    dsimp [compactRootMesh]
    push_cast
    field_simp
  have hk' : (k : ℝ) ≤ (N+1 : ℕ) := by exact_mod_cast hk
  dsimp [compactRootEdge]
  constructor
  · have := mul_nonneg hh (Nat.cast_nonneg (α := ℝ) k)
    linarith
  · have := mul_le_mul_of_nonneg_left hk' hh
    linarith

private theorem compactRootCell_subset {δ R : ℝ} (h : δ < R) (N : ℕ) (k : Fin (N+1)) :
    compactRootCell δ R N k ⊆ Ioc δ R := by
  intro u hu
  exact ⟨(compactRootEdge_mem h N k.val (by omega)).1.trans_lt hu.1,
    hu.2.trans (compactRootEdge_mem h N (k.val+1) (by omega)).2⟩

private theorem compactRootCell_unique {δ R u : ℝ} (h : δ < R) (N : ℕ)
    (hu : u ∈ Ioc δ R) : ∃ k : Fin (N+1), u ∈ compactRootCell δ R N k ∧
      ∀ j : Fin (N+1), u ∈ compactRootCell δ R N j → j = k := by
  let d := compactRootMesh δ R N
  let v := (u-δ)/d
  have hd : 0 < d := compactRootMesh_pos h N
  have hmul : d * (N+1 : ℕ) = R-δ := by dsimp [d, compactRootMesh]; push_cast; field_simp
  have hv : 0 < v := div_pos (sub_pos.mpr hu.1) hd
  have hvle : v ≤ (N+1 : ℕ) := (div_le_iff₀ hd).mpr (by nlinarith only [hu.2, hmul])
  have hcpos : 0 < ⌈v⌉₊ := Nat.ceil_pos.mpr hv
  have hcle : ⌈v⌉₊ ≤ N+1 := Nat.ceil_le.mpr hvle
  let k : Fin (N+1) := ⟨⌈v⌉₊-1, by omega⟩
  have hk : u ∈ compactRootCell δ R N k := by
    have hlow : ((⌈v⌉₊-1 : ℕ) : ℝ) < v := Nat.lt_ceil.mp (by omega)
    have hup : v ≤ ((⌈v⌉₊-1 : ℕ) : ℝ)+1 := by
      have he : ⌈v⌉₊-1+1 = ⌈v⌉₊ := by omega
      have hcast : ((⌈v⌉₊-1 : ℕ) : ℝ)+1 = (⌈v⌉₊ : ℝ) := by exact_mod_cast he
      rw [hcast]
      exact Nat.le_ceil v
    have hl := (lt_div_iff₀ hd).mp hlow
    have hh := (div_le_iff₀ hd).mp hup
    dsimp only [compactRootCell, compactRootEdge, k, Fin.val_mk]
    push_cast
    change δ + d * (⌈v⌉₊-1 : ℕ) < u ∧ u ≤ δ+d*((⌈v⌉₊-1 : ℕ)+1)
    constructor <;> nlinarith only [hl, hh]
  refine ⟨k, hk, fun j hj => ?_⟩
  dsimp only [compactRootCell, compactRootEdge] at hj
  push_cast at hj
  change δ+d*j.val < u ∧ u ≤ δ+d*(j.val+1) at hj
  have hceil : ⌈v⌉₊ = j.val+1 := by
    apply (Nat.ceil_eq_iff (by omega : j.val+1 ≠ 0)).mpr
    simp only [Nat.add_sub_cancel]
    constructor
    · apply (lt_div_iff₀ hd).mpr
      nlinarith only [hj.1]
    · apply (div_le_iff₀ hd).mpr
      push_cast
      nlinarith only [hj.2]
  apply Fin.ext
  dsimp [k]
  omega

private def compactRootStep {V : Type*} [AddCommMonoid V]
    (δ R : ℝ) (N : ℕ) (f : ℝ → V) (u : ℝ) : V :=
  ∑ k : Fin (N+1), (compactRootCell δ R N k).indicator
    (fun _ => f (compactRootEdge δ R N (k.val+1))) u

private theorem compactRootStep_approx {V : Type*} [NormedAddCommGroup V]
    {δ R η ε : ℝ} (h : δ < R) (N : ℕ) (f : ℝ → V)
    (hmod : ∀ x ∈ Icc δ R, ∀ y ∈ Icc δ R, dist x y < η → ‖f x-f y‖ < ε)
    (hmesh : compactRootMesh δ R N < η) :
    ∀ u ∈ Ioc δ R, ‖f u - compactRootStep δ R N f u‖ ≤ ε := by
  intro u hu
  obtain ⟨k, hk, huniq⟩ := compactRootCell_unique h N hu
  have hs : compactRootStep δ R N f u = f (compactRootEdge δ R N (k.val+1)) := by
    unfold compactRootStep
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem hk _
    · intro j _ hj
      exact Set.indicator_of_notMem (fun hh => hj (huniq j hh)) _
    · intro hknot
      exact (hknot (Finset.mem_univ k)).elim
  rw [hs]
  apply le_of_lt
  apply hmod u ⟨hu.1.le, hu.2⟩ _ (compactRootEdge_mem h N (k.val+1) (by omega))
  have he : compactRootEdge δ R N (k.val+1) - compactRootEdge δ R N k.val =
      compactRootMesh δ R N := by dsimp [compactRootEdge]; push_cast; ring
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hk.2)]
  have hl := hk.1
  change compactRootEdge δ R N k.val < u at hl
  linarith only [he, hl, hmesh]

private theorem compactRootStep_integral {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {δ R : ℝ} (h : δ < R)
    (N : ℕ) (f : ℝ → V) (μ : Measure ℝ) (hμ : μ (Ioc δ R) < ∞) :
    IntegrableOn (compactRootStep δ R N f) (Ioc δ R) μ ∧
      (∫ u in Ioc δ R, compactRootStep δ R N f u ∂μ) =
        ∑ k : Fin (N+1), (μ (compactRootCell δ R N k)).toReal •
          f (compactRootEdge δ R N (k.val+1)) := by
  have : IsFiniteMeasure (μ.restrict (Ioc δ R)) := ⟨by simpa using hμ⟩
  have hi (k : Fin (N+1)) : Integrable
      ((compactRootCell δ R N k).indicator (fun _ => f (compactRootEdge δ R N (k.val+1))))
      (μ.restrict (Ioc δ R)) := (integrable_const _).indicator measurableSet_Ioc
  refine ⟨integrable_finsetSum _ (fun k _ => hi k), ?_⟩
  unfold compactRootStep
  rw [integral_finsetSum _ (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  have hm : MeasurableSet (compactRootCell δ R N k) := measurableSet_Ioc
  rw [integral_indicator hm, integral_const]
  simp only [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.restrict_apply hm,
    Set.inter_eq_left.mpr (compactRootCell_subset h N k)]

private theorem compactRoot_integral_approx {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {δ R η ε : ℝ} (h : δ < R)
    (N : ℕ) (f : ℝ → V) (hf : ContinuousOn f (Icc δ R))
    (hmod : ∀ x ∈ Icc δ R, ∀ y ∈ Icc δ R, dist x y < η → ‖f x-f y‖ < ε)
    (hmesh : compactRootMesh δ R N < η) (μ : Measure ℝ) (hμ : μ (Ioc δ R) < ∞) :
    ‖(∫ u in Ioc δ R, f u ∂μ) - ∫ u in Ioc δ R, compactRootStep δ R N f u ∂μ‖ ≤
      ε * (μ (Ioc δ R)).toReal := by
  have hif := hf.integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self hμ.ne
  have his := (compactRootStep_integral h N f μ hμ).1
  rw [← integral_sub hif his]
  exact norm_setIntegral_le_of_norm_le_const hμ (compactRootStep_approx h N f hmod hmesh)

/-- Finite interval-mass convergence implies convergence of every continuous
compact-interval integral. The proof uses actual Ioc step approximations. -/
theorem tendsto_setIntegral_Ioc_of_intervalMasses {ι V : Type*} {L : Filter ι}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {δ R : ℝ} (hδR : δ < R)
    (hfinite : ∀ᶠ i in L, μ i (Ioc δ R) < ∞) (hν : ν (Ioc δ R) < ∞)
    (hcount : ∀ u v : ℝ, δ ≤ u → u ≤ v → v ≤ R →
      Tendsto (fun i => (μ i (Ioc u v)).toReal) L (𝓝 ((ν (Ioc u v)).toReal)))
    (f : ℝ → V) (hf : ContinuousOn f (Icc δ R)) :
    Tendsto (fun i => ∫ u in Ioc δ R, f u ∂μ i) L (𝓝 (∫ u in Ioc δ R, f u ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := (ν (Ioc δ R)).toReal + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hmass : ∀ᶠ i in L, (μ i (Ioc δ R)).toReal ≤ M :=
    ((hcount δ R le_rfl hδR.le le_rfl).eventually
      (Iio_mem_nhds (by dsimp [M]; linarith))).mono (fun _ hi => hi.le)
  let e := ε/(4*M)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) e he
  have hmod' : ∀ x ∈ Icc δ R, ∀ y ∈ Icc δ R, dist x y < η → ‖f x-f y‖ < e := by
    simpa only [dist_eq_norm] using hmod
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hη (sub_pos.mpr hδR))
  have hmesh : compactRootMesh δ R N < η := by
    have hh := (lt_div_iff₀ (sub_pos.mpr hδR)).mp hN
    simpa only [compactRootMesh, div_eq_mul_inv, one_mul, mul_comm] using hh
  have hsteps : Tendsto (fun i => ∫ u in Ioc δ R, compactRootStep δ R N f u ∂μ i) L
      (𝓝 (∫ u in Ioc δ R, compactRootStep δ R N f u ∂ν)) := by
    rw [(compactRootStep_integral hδR N f ν hν).2]
    have hs : Tendsto (fun i => ∑ k : Fin (N+1), (μ i (compactRootCell δ R N k)).toReal •
        f (compactRootEdge δ R N (k.val+1))) L
        (𝓝 (∑ k : Fin (N+1), (ν (compactRootCell δ R N k)).toReal •
          f (compactRootEdge δ R N (k.val+1)))) := by
      apply tendsto_finsetSum
      intro k _
      have hleft := (compactRootEdge_mem hδR N k.val (by omega)).1
      have hright := (compactRootEdge_mem hδR N (k.val+1) (by omega)).2
      have horder : compactRootEdge δ R N k.val ≤ compactRootEdge δ R N (k.val+1) := by
        have hp := compactRootMesh_pos hδR N
        dsimp [compactRootEdge]
        push_cast
        nlinarith only [hp]
      exact (hcount _ _ hleft horder hright).smul tendsto_const_nhds
    apply hs.congr'
    filter_upwards [hfinite] with i hi
    exact (compactRootStep_integral hδR N f (μ i) hi).2.symm
  have hs : ∀ᶠ i in L,
      ‖(∫ u in Ioc δ R, compactRootStep δ R N f u ∂μ i) -
        ∫ u in Ioc δ R, compactRootStep δ R N f u ∂ν‖ < ε/2 := by
    simpa only [dist_eq_norm] using hsteps.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/2))
  filter_upwards [hfinite, hmass, hs] with i hi hm hs
  rw [dist_eq_norm]
  have h₁ := compactRoot_integral_approx hδR N f hf hmod' hmesh (μ i) hi
  have h₂ := compactRoot_integral_approx hδR N f hf hmod' hmesh ν hν
  have hb₁ : ‖(∫ u in Ioc δ R, f u ∂μ i) -
      ∫ u in Ioc δ R, compactRootStep δ R N f u ∂μ i‖ ≤ e*M :=
    h₁.trans (mul_le_mul_of_nonneg_left hm he.le)
  have hb₂ : ‖(∫ u in Ioc δ R, compactRootStep δ R N f u ∂ν) -
      ∫ u in Ioc δ R, f u ∂ν‖ ≤ e*M := by
    rw [norm_sub_rev]
    exact h₂.trans (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) he.le)
  have htri := dist_triangle (∫ u in Ioc δ R, f u ∂μ i)
    (∫ u in Ioc δ R, compactRootStep δ R N f u ∂μ i) (∫ u in Ioc δ R, f u ∂ν)
  have htri' := dist_triangle (∫ u in Ioc δ R, compactRootStep δ R N f u ∂μ i)
    (∫ u in Ioc δ R, compactRootStep δ R N f u ∂ν) (∫ u in Ioc δ R, f u ∂ν)
  simp only [dist_eq_norm] at htri htri'
  have heM : e*M = ε/4 := by dsimp [e]; field_simp [ne_of_gt hM]
  nlinarith only [htri, htri', hb₁, hb₂, hs, heM]

/-- The reference root density on positive compact intervals. -/
def powerRootReferenceMeasure (q : ℝ) : Measure ℝ :=
  volume.withDensity (fun u => ENNReal.ofReal (q * u^(q-1)))

theorem powerRootReferenceMeasure_Ioc {q u v : ℝ} (hq : 0 < q) (hu : 0 < u) (huv : u ≤ v) :
    powerRootReferenceMeasure q (Ioc u v) = ENNReal.ofReal (v^q-u^q) := by
  have hc : ContinuousOn (fun x : ℝ => q*x^(q-1)) (Icc u v) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => Or.inl
      (ne_of_gt (hu.trans_le hx.1))))
  have hi : IntegrableOn (fun x : ℝ => q*x^(q-1)) (Ioc u v) volume :=
    hc.integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self (measure_Ioc_lt_top.ne)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc u v)] (fun x : ℝ => q*x^(q-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg hq.le (Real.rpow_nonneg (hu.le.trans hx.1.le) _)
  have he : (∫ x in Ioc u v, q*x^(q-1)) = v^q-u^q := by
    rw [← intervalIntegral.integral_of_le huv, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < q-1))]
    simp only [sub_add_cancel]
    field_simp [ne_of_gt hq]
  rw [powerRootReferenceMeasure, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, he]

theorem powerRootReferenceMeasure_Ioc_toReal {q u v : ℝ} (hq : 0 < q) (hu : 0 < u) (huv : u ≤ v) :
    (powerRootReferenceMeasure q (Ioc u v)).toReal = v^q-u^q := by
  rw [powerRootReferenceMeasure_Ioc hq hu huv, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (Real.rpow_le_rpow hu.le huv hq.le)

private theorem measure_Ioc_toReal_sub {μ : Measure ℝ} {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hμ : μ (Ioc 0 v) < ∞) :
    (μ (Ioc u v)).toReal = (μ (Ioc 0 v)).toReal - (μ (Ioc 0 u)).toReal := by
  have hs : Ioc 0 u ⊆ Ioc 0 v := Ioc_subset_Ioc le_rfl huv
  have ht : Ioc u v ⊆ Ioc 0 v := Ioc_subset_Ioc hu le_rfl
  have hd : Disjoint (Ioc (0:ℝ) u) (Ioc u v) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  have hadd : μ (Ioc 0 v) = μ (Ioc 0 u) + μ (Ioc u v) := by
    rw [← Ioc_union_Ioc_eq_Ioc hu huv]
    exact measure_union hd measurableSet_Ioc
  have hr := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add ((measure_mono hs).trans_lt hμ).ne ((measure_mono ht).trans_lt hμ).ne] at hr
  linarith only [hr]

/-- The compact-interval weak-convergence step in Lemma 7.5, for arbitrary
continuous real or complex integrands on the closed interval. -/
theorem PowerCounting.tendsto_setIntegral_empirical_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : ℕ → ℝ} {q c δ R : ℝ} (h : PowerCounting a q c)
    (hδ : 0 < δ) (hδR : δ < R) (f : ℝ → V) (hf : ContinuousOn f (Icc δ R)) :
    Tendsto (fun T => ∫ u in Ioc δ R, f u ∂empiricalPositiveRootMeasure a T) atTop
      (𝓝 (∫ u in Ioc δ R, f u ∂powerRootReferenceMeasure q)) := by
  obtain ⟨C, hC, hb⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  have hR : 0 < R := hδ.trans hδR
  have hfinite : ∀ᶠ T : ℝ in atTop, empiricalPositiveRootMeasure a T (Ioc 0 R) < ∞ := by
    filter_upwards [hb] with T hT
    exact (hT R hR).trans_lt ENNReal.ofReal_lt_top
  apply tendsto_setIntegral_Ioc_of_intervalMasses (empiricalPositiveRootMeasure a)
    (powerRootReferenceMeasure q) hδR
    (hfinite.mono (fun T hT => (measure_mono (Ioc_subset_Ioc hδ.le le_rfl)).trans_lt hT))
    (by rw [powerRootReferenceMeasure_Ioc h.2.1 hδ hδR.le]; exact ENNReal.ofReal_lt_top) _ f hf
  intro u v hδu huv hvR
  have hu : 0 < u := hδ.trans_le hδu
  have hv : 0 < v := hu.trans_le huv
  rw [powerRootReferenceMeasure_Ioc_toReal h.2.1 hu huv]
  apply ((h.tendsto_empiricalPositiveRootMeasure_Ioc hv).sub
    (h.tendsto_empiricalPositiveRootMeasure_Ioc hu)).congr'
  filter_upwards [hfinite] with T hT
  exact (measure_Ioc_toReal_sub hu.le huv
    ((measure_mono (Ioc_subset_Ioc le_rfl hvR)).trans_lt hT)).symm

/-- The reference integral is exactly the integral against q*u^(q-1) du. -/
theorem setIntegral_powerRootReferenceMeasure {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q δ R : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) (f : ℝ → V) :
    (∫ u in Ioc δ R, f u ∂powerRootReferenceMeasure q) =
      ∫ u in Ioc δ R, (q*u^(q-1)) • f u := by
  have hm : Measurable (fun u : ℝ => ENNReal.ofReal (q*u^(q-1))) := by fun_prop
  rw [powerRootReferenceMeasure, restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg hq.le (Real.rpow_nonneg (hδ.le.trans hu.1.le) _))]

/-- The exact density form of compact empirical integration. -/
theorem PowerCounting.tendsto_setIntegral_empirical_compact_density {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : ℕ → ℝ} {q c δ R : ℝ} (h : PowerCounting a q c)
    (hδ : 0 < δ) (hδR : δ < R) (f : ℝ → V) (hf : ContinuousOn f (Icc δ R)) :
    Tendsto (fun T => ∫ u in Ioc δ R, f u ∂empiricalPositiveRootMeasure a T) atTop
      (𝓝 (∫ u in Ioc δ R, (q*u^(q-1)) • f u)) := by
  rw [← setIntegral_powerRootReferenceMeasure h.2.1 hδ f]
  exact h.tendsto_setIntegral_empirical_compact hδ hδR f hf

/-- Finite-net upgrade on a compact parameter set for jointly continuous
integrands. This is the uniformity argument used in Lemma 7.5. -/
theorem tendstoUniformlyOn_setIntegral_Ioc_of_intervalMasses {ι P V : Type*} {L : Filter ι}
    [PseudoMetricSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {δ R : ℝ} (hδR : δ < R)
    (hfinite : ∀ᶠ i in L, μ i (Ioc δ R) < ∞) (hν : ν (Ioc δ R) < ∞)
    (hcount : ∀ u v : ℝ, δ ≤ u → u ≤ v → v ≤ R →
      Tendsto (fun i => (μ i (Ioc u v)).toReal) L (𝓝 ((ν (Ioc u v)).toReal)))
    {K : Set P} (hK : IsCompact K) (F : P → ℝ → V)
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ Icc δ R)) :
    TendstoUniformlyOn (fun i p => ∫ u in Ioc δ R, F p u ∂μ i)
      (fun p => ∫ u in Ioc δ R, F p u ∂ν) L K := by
  have hslice (p : P) (hp : p ∈ K) : ContinuousOn (F p) (Icc δ R) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hp, hu⟩)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M := (ν (Ioc δ R)).toReal + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hmass : ∀ᶠ i in L, (μ i (Ioc δ R)).toReal ≤ M :=
    ((hcount δ R le_rfl hδR.le le_rfl).eventually
      (Iio_mem_nhds (by dsimp [M]; linarith))).mono (fun _ hi => hi.le)
  let e := ε/(4*M)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hF) e he
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ.totallyBounded : TotallyBounded (Set.univ : Set K)) η hη
  have hnet : ∀ᶠ i in L, ∀ p ∈ s,
      ‖(∫ u in Ioc δ R, F (p : P) u ∂μ i) - ∫ u in Ioc δ R, F (p : P) u ∂ν‖ < ε/2 := by
    apply hs.eventually_all.mpr
    intro p _
    have hp := tendsto_setIntegral_Ioc_of_intervalMasses μ ν hδR hfinite hν hcount
      (F p) (hslice p p.property)
    simpa only [dist_eq_norm] using hp.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/2))
  filter_upwards [hfinite, hmass, hnet] with i hi hm hnet p hp
  obtain ⟨b, hbs, hpb⟩ : ∃ b ∈ s, dist (⟨p, hp⟩ : K) b < η := by
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ (⟨p, hp⟩ : K)))
    obtain ⟨hbs, hball⟩ := Set.mem_iUnion.mp hb
    exact ⟨b, hbs, hball⟩
  have hclose (u : ℝ) (hu : u ∈ Ioc δ R) : ‖F p u-F (b : P) u‖ ≤ e := by
    have hd : dist (p, u) ((b : P), u) < η := by
      change dist p (b : P) < η at hpb
      simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist p (b : P))] using hpb
    simpa only [Function.uncurry_apply_pair, dist_eq_norm] using
      (hmod (p, u) ⟨hp, hu.1.le, hu.2⟩ ((b : P), u) ⟨b.property, hu.1.le, hu.2⟩ hd).le
  have hvar (κ : Measure ℝ) (hκ : κ (Ioc δ R) < ∞) :
      ‖(∫ u in Ioc δ R, F p u ∂κ) - ∫ u in Ioc δ R, F (b : P) u ∂κ‖ ≤
        e * (κ (Ioc δ R)).toReal := by
    rw [← integral_sub
      ((hslice p hp).integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self hκ.ne)
      ((hslice b b.property).integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self hκ.ne)]
    exact norm_setIntegral_le_of_norm_le_const hκ hclose
  have hb₁ := (hvar (μ i) hi).trans (mul_le_mul_of_nonneg_left hm he.le)
  have hb₂ : ‖(∫ u in Ioc δ R, F (b : P) u ∂ν) - ∫ u in Ioc δ R, F p u ∂ν‖ ≤ e*M := by
    rw [norm_sub_rev]
    exact (hvar ν hν).trans (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) he.le)
  have hmid := hnet b hbs
  rw [dist_comm, dist_eq_norm]
  have htri := dist_triangle (∫ u in Ioc δ R, F p u ∂μ i)
    (∫ u in Ioc δ R, F (b : P) u ∂μ i) (∫ u in Ioc δ R, F p u ∂ν)
  have htri' := dist_triangle (∫ u in Ioc δ R, F (b : P) u ∂μ i)
    (∫ u in Ioc δ R, F (b : P) u ∂ν) (∫ u in Ioc δ R, F p u ∂ν)
  simp only [dist_eq_norm] at htri htri'
  have heM : e*M = ε/4 := by dsimp [e]; field_simp [ne_of_gt hM]
  nlinarith only [htri, htri', hb₁, hb₂, hmid, heM]

theorem PowerCounting.tendsto_empiricalPositiveRootMeasure_Ioc_between
    {a : ℕ → ℝ} {q c u v : ℝ} (h : PowerCounting a q c) (hu : 0 < u) (huv : u ≤ v) :
    Tendsto (fun T => (empiricalPositiveRootMeasure a T (Ioc u v)).toReal) atTop (𝓝 (v^q-u^q)) := by
  have hv := hu.trans_le huv
  obtain ⟨C, hC, hb⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  apply ((h.tendsto_empiricalPositiveRootMeasure_Ioc hv).sub
    (h.tendsto_empiricalPositiveRootMeasure_Ioc hu)).congr'
  filter_upwards [hb] with T hT
  exact (measure_Ioc_toReal_sub hu.le huv ((hT v hv).trans_lt ENNReal.ofReal_lt_top)).symm

/-- Locally uniform compact-interval empirical integration in a compact
parameter, with no extra boundedness hypothesis beyond joint continuity. -/
theorem PowerCounting.tendstoUniformlyOn_setIntegral_empirical_compact {P V : Type*}
    [PseudoMetricSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : ℕ → ℝ} {q c δ R : ℝ} (h : PowerCounting a q c)
    (hδ : 0 < δ) (hδR : δ < R) {K : Set P} (hK : IsCompact K)
    (F : P → ℝ → V) (hF : ContinuousOn (Function.uncurry F) (K ×ˢ Icc δ R)) :
    TendstoUniformlyOn (fun T p => ∫ u in Ioc δ R, F p u ∂empiricalPositiveRootMeasure a T)
      (fun p => ∫ u in Ioc δ R, F p u ∂powerRootReferenceMeasure q) atTop K := by
  obtain ⟨C, hC, hb⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  have hfinite : ∀ᶠ T : ℝ in atTop, empiricalPositiveRootMeasure a T (Ioc δ R) < ∞ := by
    filter_upwards [hb] with T hT
    exact (measure_mono (Ioc_subset_Ioc hδ.le le_rfl)).trans_lt
      ((hT R (hδ.trans hδR)).trans_lt ENNReal.ofReal_lt_top)
  apply tendstoUniformlyOn_setIntegral_Ioc_of_intervalMasses (empiricalPositiveRootMeasure a)
    (powerRootReferenceMeasure q) hδR hfinite
    (by rw [powerRootReferenceMeasure_Ioc h.2.1 hδ hδR.le]; exact ENNReal.ofReal_lt_top) _ hK F hF
  intro u v hδu huv hvR
  rw [powerRootReferenceMeasure_Ioc_toReal h.2.1 (hδ.trans_le hδu) huv]
  exact h.tendsto_empiricalPositiveRootMeasure_Ioc_between (hδ.trans_le hδu) huv

/-- The uniform conclusion with the source density written explicitly. -/
theorem PowerCounting.tendstoUniformlyOn_setIntegral_empirical_compact_density {P V : Type*}
    [PseudoMetricSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : ℕ → ℝ} {q c δ R : ℝ} (h : PowerCounting a q c)
    (hδ : 0 < δ) (hδR : δ < R) {K : Set P} (hK : IsCompact K)
    (F : P → ℝ → V) (hF : ContinuousOn (Function.uncurry F) (K ×ˢ Icc δ R)) :
    TendstoUniformlyOn (fun T p => ∫ u in Ioc δ R, F p u ∂empiricalPositiveRootMeasure a T)
      (fun p => ∫ u in Ioc δ R, (q*u^(q-1)) • F p u) atTop K := by
  have he : (fun p => ∫ u in Ioc δ R, F p u ∂powerRootReferenceMeasure q) =
      (fun p => ∫ u in Ioc δ R, (q*u^(q-1)) • F p u) := by
    funext p
    exact setIntegral_powerRootReferenceMeasure h.2.1 hδ (F p)
  rw [← he]
  exact h.tendstoUniformlyOn_setIntegral_empirical_compact hδ hδR hK F hF

/-- The principal-log argument avoids the branch cut off the real z-axis. -/
theorem rootLogArgument_mem_slitPlane {z : ℂ} {u : ℝ} (hz : z.im ≠ 0) (hu : 0 < u) :
    1-z^2/(u : ℂ)^2 ∈ Complex.slitPlane := by
  have hw : (z/(u : ℂ)).im ≠ 0 := by
    simpa only [Complex.div_ofReal_im] using div_ne_zero hz (ne_of_gt hu)
  have h : 1-(z/(u : ℂ))^2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hr : (z/(u : ℂ)).re = 0
    · left
      simp only [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re, hr,
        zero_mul, zero_sub]
      nlinarith only [sq_nonneg (z/(u : ℂ)).im]
    · right
      simp only [Complex.sub_im, Complex.one_im, pow_two, Complex.mul_im]
      have hn := mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hr) hw
      intro he
      apply hn
      nlinarith only [he]
  simpa only [div_pow] using h

/-- The source logarithmic integrand on a positive compact root interval. -/
def compactRootLog (z : ℂ) (u : ℝ) : ℂ := Complex.log (1-z^2/(u : ℂ)^2)

theorem continuousOn_compactRootLog {K : Set ℂ} {δ R : ℝ} (hδ : 0 < δ)
    (hK : ∀ z ∈ K, z.im ≠ 0) :
    ContinuousOn (Function.uncurry compactRootLog) (K ×ˢ Icc δ R) := by
  have hn : ContinuousOn (fun p : ℂ × ℝ => p.1^2) (K ×ˢ Icc δ R) := by fun_prop
  have hd : ContinuousOn (fun p : ℂ × ℝ => (p.2 : ℂ)^2) (K ×ˢ Icc δ R) := by fun_prop
  have he : ∀ p ∈ K ×ˢ Icc δ R, (p.2 : ℂ)^2 ≠ 0 := by
    intro p hp
    exact pow_ne_zero 2 (by exact_mod_cast (ne_of_gt (hδ.trans_le hp.2.1)))
  exact (continuousOn_const.sub (hn.div hd he)).clog
    (fun p hp => rootLogArgument_mem_slitPlane (hK p.1 hp.1) (hδ.trans_le hp.2.1))

/-- Exact uniform convergence of the compact logarithmic phase truncation,
with the original off-real branch and explicit reference density. -/
theorem PowerCounting.tendstoUniformlyOn_compactRootLog {a : ℕ → ℝ} {q c δ R : ℝ}
    (h : PowerCounting a q c) (hδ : 0 < δ) (hδR : δ < R) {K : Set ℂ}
    (hK : IsCompact K) (hreal : ∀ z ∈ K, z.im ≠ 0) :
    TendstoUniformlyOn (fun T z => ∫ u in Ioc δ R, compactRootLog z u ∂empiricalPositiveRootMeasure a T)
      (fun z => ∫ u in Ioc δ R, (q*u^(q-1)) • compactRootLog z u) atTop K :=
  h.tendstoUniformlyOn_setIntegral_empirical_compact_density hδ hδR hK compactRootLog
    (continuousOn_compactRootLog hδ hreal)

end InfiniteDyson
