module

public import InfiniteDyson.TsaiGapDisplacement

/-! Weighted clipping and the finite-head cleanup after Assiotis–Li,
arXiv:2609.26386v1, Lemma 8.17, (8.50). The actual finite-SDE estimate
is imported unchanged; all constants below preserve its independence
from the finite-row index. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The weighted clipping calculation displayed after (8.50). -/
theorem weighted_clipped_sublinear_bound {a C E : ℝ} {m M : ℤ}
    (ha : 0 < a) (hC : 0 ≤ C) (hM : 1 ≤ M) (hMm : M ≤ m)
    (hE : E ≤ C*(1+|(M : ℝ)|^a)) : (m : ℝ)^(-a)*E ≤ 2*C := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hM.trans hMm
  have hmr0 : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hmr
  have hp := Real.rpow_le_rpow (show (0 : ℝ) ≤ M by linarith) (show (M : ℝ) ≤ m by exact_mod_cast hMm) ha.le
  have h1 := Real.one_le_rpow hmr ha.le
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ M)] at hE
  have hbound : E ≤ 2*C*(m : ℝ)^a := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hmr0.le (-a))
  have hprod : (m : ℝ)^(-a)*(m : ℝ)^a = 1 := by
    rw [← Real.rpow_add hmr0]
    simp only [neg_add_cancel, Real.rpow_zero]
  nlinarith

/-- Actual positive-target weighted estimate, including clipped empty
sums. It is uniform even when the requested target exceeds the right
physical endpoint. -/
theorem FiniteDysonSolution.ae_tsai_weighted_positive_gap_displacement
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time mΩ}
    {B X : Particles Ω} {β κ ρ Cl : ℝ} {L U : ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β (Finset.Icc L U) x X)
    (hB : BrownianFamily P F B) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hCl : 0 ≤ Cl) (hinit : ∀ i ∈ Finset.Ico L U, realGaps x i ≤ Cl)
    {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (Q : Fin (n+1) → ℤ → Time → Ω → ℝ)
    (hQ : ∀ j i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i+1) t ω-
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω)
    (ell : ℤ → Time → Ω → ℝ)
    (hbelow : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i ∈ Finset.Ico L U,
      ell i t ω ≤ realGaps (fun z => X z t ω) i) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, TsaiCommonBlockBounds κ ρ β T n Q ell B k ω →
      L ≤ tsaiBlockBoundary (1/κ) (k+2) (-1) → ∀ target : ℤ, 0 < target → ∀ t ≤ T,
      (target : ℝ)^(κ-1)*
        |∑ i ∈ Finset.Ico 0 (min target U), (realGaps (fun z => X z t ω) i-realGaps x i)| ≤
          2*tsaiPositiveDisplacementConstant β κ ρ Cl T n k hκ hκ1 := by
  filter_upwards [hX.ae_tsai_positive_gap_displacement hB hβ hκ hκ1 hρ hCl hinit hT hn Q hQ ell hbelow] with ω hω
  intro k hc hL target htarget t ht
  have hC := tsaiPositiveDisplacementConstant_nonneg hβ hκ hκ1 hρ hCl T n k
  by_cases hM : 1 ≤ min target U
  · have hh := weighted_clipped_sublinear_bound (by linarith : 0 < 1-κ) hC hM (min_le_left target U)
      (hω k hc hL target htarget t ht)
    simpa only [neg_sub, zero_sub, sub_eq_add_neg, neg_add_rev, neg_neg, zero_add] using! hh
  · have hempty : Finset.Ico 0 (min target U) = ∅ := by
      ext i
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
      omega
    simp only [hempty, Finset.sum_empty, abs_zero, mul_zero]
    positivity

/-- Any supplied finite collection of continuous paths has one compact
bound for every partial sum, uniformly over all subsets of its labels.
This is the deterministic input for each discarded finite system. -/
theorem exists_finite_partial_sum_compact_bound (A : Finset ℤ) (f : ℤ → Time → ℝ)
    (hf : ∀ i ∈ A, Continuous (f i)) (T : Time) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℤ, S ⊆ A → ∀ t ≤ T, |∑ i ∈ S, f i t| ≤ C := by
  let F : Time → ℝ := fun t => ∑ i ∈ A, |f i t|
  have hFc : Continuous F := continuous_finsetSum A (fun i hi => (hf i hi).abs)
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : Time) ≤ T from zero_le)) hFc.continuousOn
  refine ⟨F u, Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
  intro S hSA t ht
  calc
    _ ≤ ∑ i ∈ S, |f i t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ A, |f i t| := Finset.sum_le_sum_of_subset_of_nonneg hSA (fun i _ _ => abs_nonneg _)
    _ ≤ F u := hmax ⟨zero_le, ht⟩

/-- The normalized positive integer weight is at most one. -/
theorem integer_negative_power_le_one {κ : ℝ} (hκ : κ ≤ 1) {m : ℤ} (hm : 1 ≤ m) :
    (m : ℝ)^(κ-1) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by linarith)

/-- Compact partial-sum control also bounds every normalized nonzero
integer target. No estimate at an infinite endpoint is required. -/
theorem exists_finite_weighted_partial_sum_compact_bound (A : Finset ℤ) (f : ℤ → Time → ℝ)
    (hf : ∀ i ∈ A, Continuous (f i)) (T : Time) {κ : ℝ} (hκ : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℤ, S ⊆ A → ∀ t ≤ T, ∀ m : ℤ, m ≠ 0 →
      |(m : ℝ)|^(κ-1)*|∑ i ∈ S, f i t| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_finite_partial_sum_compact_bound A f hf T
  refine ⟨C, hC, ?_⟩
  intro S hSA t ht m hm
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast (Int.one_le_abs hm)
  have hw := Real.rpow_le_one_of_one_le_of_nonpos hm1 (show κ-1 ≤ 0 by linarith)
  calc
    _ ≤ 1*|∑ i ∈ S, f i t| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ ≤ C := by simpa only [one_mul] using hbound S hSA t ht

/-- An eventually uniform tail and individually bounded finite systems
have one uniform bound for every system. This is precisely the finite-head
absorption used in the last paragraph of Lemma 8.17. -/
theorem finite_head_eventual_uniform_bound {ι : Type*} (f : ℕ → ι → ℝ) (S : Set ι)
    (hhead : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ S, f N i ≤ C)
    {A : ℝ} (hA : 0 ≤ A) (htail : ∀ᶠ N in atTop, ∀ i ∈ S, f N i ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N i, i ∈ S → f N i ≤ C := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 htail
  choose C hC hbound using hhead
  refine ⟨A+∑ N ∈ Finset.range N₀, C N, add_nonneg hA (Finset.sum_nonneg (fun N _ => hC N)), ?_⟩
  intro N i hi
  by_cases hN : N < N₀
  · have hterm : C N ≤ ∑ N ∈ Finset.range N₀, C N :=
      Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr hN)
    exact (hbound N i hi).trans (by linarith)
  · have htail' := hN₀ N (le_of_not_gt hN) i hi
    have hsum := Finset.sum_nonneg (fun N (_ : N ∈ Finset.range N₀) => hC N)
    linarith

/-- Countably many actual finite systems share the same positive-target
weighted tail bound on the common event. Padded coordinate convergence is
used only to place the single fixed left buffer inside all sufficiently
large finite rows. -/
theorem ae_uniform_eventual_positive_weighted_gap_displacement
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
    ∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N in atTop, ∀ target : ℤ, 0 < target → ∀ t ≤ T,
      (target : ℝ)^(κ-1)*|∑ i ∈ Finset.Ico 0 (min target (a N).right),
        (realGaps (fun z => XN N z t ω) i-realGaps (a N).positions i)| ≤ A := by
  have heach (N : ℕ) := (hXN N).ae_tsai_weighted_positive_gap_displacement hB hβ hκ hκ1 hρ hCl
    (hinit N) hT hn Q hQ ell (hbelow.mono (fun ω hω => hω N))
  filter_upwards [ae_all_iff.mpr heach, hcommon] with ω hω hc
  obtain ⟨K, hK⟩ := hc
  refine ⟨2*tsaiPositiveDisplacementConstant β κ ρ Cl T n K hκ hκ1,
    by positivity [tsaiPositiveDisplacementConstant_nonneg hβ hκ hκ1 hρ hCl T n K], ?_⟩
  filter_upwards [eventually_mem_labels_of_padded_tendsto
    (hlim (tsaiBlockBoundary (1/κ) (K+2) (-1)))] with N hN
  have hL : (a N).left ≤ tsaiBlockBoundary (1/κ) (K+2) (-1) := (Finset.mem_Icc.mp hN).1
  exact hω N K (hK K le_rfl) hL

/-- The eventual positive-label half of the cumulative particle bound
required by `RegularGapLimitInput`, with no row-dependent constants. -/
theorem ae_uniform_eventual_positive_particle_displacement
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
    ∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N in atTop, ∀ t ≤ T, ∀ i ∈ (a N).labels, 0 < i →
      |(XN N i t ω-XN N 0 t ω)-((a N).positions i-(a N).positions 0)| ≤ A*|(i : ℝ)|^(1-κ) := by
  have heach (N : ℕ) := (hXN N).ae_tsai_positive_gap_displacement hB hβ hκ hκ1 hρ hCl
    (hinit N) hT hn Q hQ ell (hbelow.mono (fun ω hω => hω N))
  filter_upwards [ae_all_iff.mpr heach, hcommon] with ω hω hc
  obtain ⟨K, hK⟩ := hc
  let C := tsaiPositiveDisplacementConstant β κ ρ Cl T n K hκ hκ1
  have hC : 0 ≤ C := tsaiPositiveDisplacementConstant_nonneg hβ hκ hκ1 hρ hCl T n K
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_mem_labels_of_padded_tendsto
    (hlim (tsaiBlockBoundary (1/κ) (K+2) (-1)))] with N hN
  intro t ht i hi hipos
  have hL : (a N).left ≤ tsaiBlockBoundary (1/κ) (K+2) (-1) := (Finset.mem_Icc.mp hN).1
  have hiU : i ≤ (a N).right := (Finset.mem_Icc.mp hi).2
  have hb := hω N K (hK K le_rfl) hL i hipos t ht
  rw [min_eq_left hiU, Finset.sum_sub_distrib, sum_realGaps_Ico _ hipos.le,
    sum_realGaps_Ico _ hipos.le] at hb
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show (1 : ℤ) ≤ i by omega)
  have hone := Real.one_le_rpow hi1 (show 0 ≤ 1-κ by linarith)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ i by linarith)] at hb ⊢
  nlinarith

/-- The actual finite positive gap displacement, retaining only active
finite gap labels even for a discarded row not containing zero. -/
def positiveFiniteGapDisplacement (L U : ℤ) (f : ℤ → ℝ) (target : ℤ) : ℝ :=
  ∑ i ∈ Finset.Ico 0 target ∩ Finset.Ico L U, f i

/-- Once zero belongs to the finite row, active intersection is precisely
the paper's right-clipped positive target. -/
theorem positive_gap_interval_inter_eq {L U target : ℤ} (hL : L ≤ 0) :
    Finset.Ico 0 target ∩ Finset.Ico L U = Finset.Ico 0 (min target U) := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_Ico]
  omega

/-- Every actual finite system admits the compact weighted partial-sum
bound used to absorb the finitely many discarded systems. -/
theorem FiniteDysonSolution.ae_finite_weighted_gap_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time mΩ}
    {B X : Particles Ω} {β κ : ℝ} {L U : ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β (Finset.Icc L U) x X) (hκ : κ ≤ 1) (T : Time) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ target : ℤ, 0 < target →
      (target : ℝ)^(κ-1)*
        |positiveFiniteGapDisplacement L U (fun i => realGaps (fun j => X j t ω) i-realGaps x i) target| ≤ C := by
  filter_upwards [hX.2] with ω hω
  have hcont (i : ℤ) (hi : i ∈ Finset.Ico L U) :
      Continuous (fun t => realGaps (fun j => X j t ω) i-realGaps x i) := by
    have hi' := Finset.mem_Ico.mp hi
    have hi0 : i ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨hi'.1, hi'.2.le⟩
    have hi1 : i+1 ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ((hω.1 (i+1) hi1).sub (hω.1 i hi0)).sub continuous_const
  obtain ⟨C, hC, hbound⟩ := exists_finite_weighted_partial_sum_compact_bound (Finset.Ico L U)
    (fun i t => realGaps (fun j => X j t ω) i-realGaps x i) hcont T hκ
  refine ⟨C, hC, ?_⟩
  intro t ht target htarget
  have hh := hbound (Finset.Ico 0 target ∩ Finset.Ico L U) Finset.inter_subset_right t ht target (ne_of_gt htarget)
  simpa only [positiveFiniteGapDisplacement, abs_of_pos (show (0 : ℝ) < target by exact_mod_cast htarget)] using! hh

/-- The positive half of the complete all-system bound (8.22), including
all finitely many discarded finite systems. Only a common block event and
an explicitly supplied common lower gap comparison are used. -/
theorem ae_uniform_positive_weighted_gap_displacement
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
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ N t, t ≤ T → ∀ target : ℤ, 0 < target →
      (target : ℝ)^(κ-1)*|positiveFiniteGapDisplacement (a N).left (a N).right
        (fun i => realGaps (fun z => XN N z t ω) i-realGaps (a N).positions i) target| ≤ C := by
  have htail := ae_uniform_eventual_positive_weighted_gap_displacement hB hβ hκ hκ1 hρ hCl
    hXN hinit hlim hT hn Q hQ ell hbelow hcommon
  have hhead := ae_all_iff.mpr (fun N => (hXN N).ae_finite_weighted_gap_bound hκ1.le T)
  filter_upwards [htail, hhead] with ω ht hh
  obtain ⟨A, hA, htailA⟩ := ht
  let S : Set (Time × ℤ) := {p | p.1 ≤ T ∧ 0 < p.2}
  let f : ℕ → Time × ℤ → ℝ := fun N p => (p.2 : ℝ)^(κ-1)*
    |positiveFiniteGapDisplacement (a N).left (a N).right
      (fun i => realGaps (fun z => XN N z p.1 ω) i-realGaps (a N).positions i) p.2|
  have htail' : ∀ᶠ N in atTop, ∀ p ∈ S, f N p ≤ A := by
    filter_upwards [htailA, eventually_mem_labels_of_padded_tendsto (hlim 0)] with N hN h0
    intro p hp
    have hL : (a N).left ≤ 0 := (Finset.mem_Icc.mp h0).1
    dsimp only [f, positiveFiniteGapDisplacement]
    rw [positive_gap_interval_inter_eq hL]
    exact hN p.2 hp.2 p.1 hp.1
  have hhead' : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, f N p ≤ C := by
    intro N
    obtain ⟨C, hC, hc⟩ := hh N
    exact ⟨C, hC, fun p hp => hc p.1 hp.1 p.2 hp.2⟩
  obtain ⟨C, hC, hbound⟩ := finite_head_eventual_uniform_bound f S hhead' hA htail'
  exact ⟨C, hC, fun N t ht target htarget => hbound N (t,target) ⟨ht, htarget⟩⟩

/-- The unsigned finite cumulative gap discrepancy; absolute values make
this identical to either orientation of the source cumulative gap. -/
def finiteGapDisplacement (L U : ℤ) (f : ℤ → ℝ) (target : ℤ) : ℝ :=
  ∑ i ∈ gapBlock target ∩ Finset.Ico L U, f i

theorem finiteGapDisplacement_eq_positive {L U target : ℤ} (f : ℤ → ℝ) (ht : 0 ≤ target) :
    finiteGapDisplacement L U f target = positiveFiniteGapDisplacement L U f target := by
  simp only [finiteGapDisplacement, positiveFiniteGapDisplacement, gapBlock, min_eq_left ht, max_eq_right ht]

/-- Exact reflection of active gap labels, including the half-integer
shift `i↦−i−1` and both physical finite endpoints. -/
theorem positiveFiniteGapDisplacement_reflection (L U target : ℤ) (f : ℤ → ℝ) :
    positiveFiniteGapDisplacement (-U) (-L) (fun i => f (-i-1)) target =
      ∑ i ∈ Finset.Ico (-target) 0 ∩ Finset.Ico L U, f i := by
  unfold positiveFiniteGapDisplacement
  apply Finset.sum_bij (fun i _ => -i-1)
  · intro i hi
    simp only [Finset.mem_inter, Finset.mem_Ico] at hi ⊢
    omega
  · intro i hi j hj he
    omega
  · intro j hj
    refine ⟨-j-1, ?_, by omega⟩
    simp only [Finset.mem_inter, Finset.mem_Ico] at hj ⊢
    omega
  · intro i hi
    rfl

/-- The reflected positive interval is exactly a negative source target. -/
theorem finiteGapDisplacement_eq_reflected_positive {L U target : ℤ} (f : ℤ → ℝ) (ht : target ≤ 0) :
    finiteGapDisplacement L U f target =
      positiveFiniteGapDisplacement (-U) (-L) (fun i => f (-i-1)) (-target) := by
  rw [positiveFiniteGapDisplacement_reflection]
  simp only [finiteGapDisplacement, gapBlock, min_eq_right ht, max_eq_left ht, neg_neg]

/-- Two positive-target estimates, one on the reflected finite system,
combine to the full two-sided normalized displacement estimate. -/
theorem two_sided_finite_gap_bound_of_positive_reflection {L U : ℤ} {f : ℤ → ℝ}
    {κ Cp Cm : ℝ} (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm)
    (hp : ∀ target : ℤ, 0 < target →
      (target : ℝ)^(κ-1)*|positiveFiniteGapDisplacement L U f target| ≤ Cp)
    (hm : ∀ target : ℤ, 0 < target →
      (target : ℝ)^(κ-1)*|positiveFiniteGapDisplacement (-U) (-L) (fun i => f (-i-1)) target| ≤ Cm) :
    ∀ target : ℤ, target ≠ 0 → |(target : ℝ)|^(κ-1)*|finiteGapDisplacement L U f target| ≤ Cp+Cm := by
  intro target htarget
  by_cases ht : 0 < target
  · rw [finiteGapDisplacement_eq_positive f ht.le, abs_of_pos (show (0 : ℝ) < target by exact_mod_cast ht)]
    exact (hp target ht).trans (le_add_of_nonneg_right hCm)
  · have ht' : target < 0 := lt_of_le_of_ne (le_of_not_gt ht) htarget
    rw [finiteGapDisplacement_eq_reflected_positive f ht'.le]
    have hh := hm (-target) (by omega)
    have he : |(target : ℝ)| = ((-target : ℤ) : ℝ) := by rw [Int.cast_neg, abs_of_neg (by exact_mod_cast ht')]
    rw [he]
    exact hh.trans (le_add_of_nonneg_left hCp)

end
end InfiniteDyson
