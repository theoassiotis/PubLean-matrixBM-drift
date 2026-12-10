module

public import InfiniteDyson.FiniteCanonicalEmbedding
public import InfiniteDyson.InterpolationDenominators

/-! Finite strictly decreasing perturbations of nonnegative root coordinates.
A prescribed zero multiplicity is absorbed into small positive inner roots,
while the total degree and the fixed cutoff are preserved. -/

@[expose] public section

open Filter Set Finset MeasureTheory
open scoped Topology BigOperators

namespace InfiniteDyson
noncomputable section

/-- A positive perturbation small enough to preserve the original strict cutoff. -/
def finiteRootPerturbationScale (c a : ℝ) (m N : ℕ) : ℝ :=
  (c - a) / (2 * ((m : ℝ) + 1) * ((N : ℝ) + 1))

theorem finiteRootPerturbationScale_pos {c a : ℝ} (h : a < c) (m N : ℕ) :
    0 < finiteRootPerturbationScale c a m N := by
  unfold finiteRootPerturbationScale
  positivity

theorem finiteRootPerturbationScale_tendsto_zero (c a : ℝ) (m : ℕ) :
    Tendsto (finiteRootPerturbationScale c a m) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul
    ((c - a) / (2 * ((m : ℝ) + 1)))
  convert! h using 1
  · funext N
    dsimp only [finiteRootPerturbationScale]
    field_simp
  · simp

/-- Strictly decreasing finite padding, with all old zero coordinates inside
the chosen degree replaced by positive distinct points. -/
def finiteStrictRootValue (a : ℕ → ℝ) (m N j : ℕ) (c : ℝ) : ℝ :=
  if j < m then a j + finiteRootPerturbationScale c (a 0) m N * (m - j : ℕ) else 0

theorem finiteStrictRootValue_pos {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {c : ℝ} (hcut : a 0 < c) {m N j : ℕ} (hj : j < m) :
    0 < finiteStrictRootValue a m N j c := by
  rw [finiteStrictRootValue, ite_eq_left hj]
  have hp := finiteRootPerturbationScale_pos hcut m N
  have hmj : (0 : ℝ) < (m - j : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  exact add_pos_of_nonneg_of_pos (ha j) (mul_pos hp hmj)

theorem finiteStrictRootValue_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {c : ℝ} (hcut : a 0 < c) (m N j : ℕ) : 0 ≤ finiteStrictRootValue a m N j c := by
  by_cases hj : j < m
  · exact (finiteStrictRootValue_pos ha hcut hj).le
  · simp only [finiteStrictRootValue, ite_eq_right hj, le_refl]

theorem finiteStrictRootValue_strict {a : ℕ → ℝ} (ha : Antitone a)
    {c : ℝ} (hcut : a 0 < c) {m N i j : ℕ} (hij : i < j) (hj : j < m) :
    finiteStrictRootValue a m N j c < finiteStrictRootValue a m N i c := by
  rw [finiteStrictRootValue, ite_eq_left hj, finiteStrictRootValue, ite_eq_left (hij.trans hj)]
  have hp := finiteRootPerturbationScale_pos hcut m N
  have hdiff : ((m - j : ℕ) : ℝ) < ((m - i : ℕ) : ℝ) := by
    exact_mod_cast (show m - j < m - i by omega)
  exact add_lt_add_of_le_of_lt (ha hij.le) (mul_lt_mul_of_pos_left hdiff hp)

theorem finiteStrictRootValue_antitone {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hanti : Antitone a) {c : ℝ} (hcut : a 0 < c) (m N : ℕ) :
    Antitone (fun j => finiteStrictRootValue a m N j c) := by
  intro i j hij
  change finiteStrictRootValue a m N j c ≤ finiteStrictRootValue a m N i c
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  by_cases hj : j < m
  · exact (finiteStrictRootValue_strict hanti hcut hij hj).le
  · rw [show finiteStrictRootValue a m N j c = 0 by simp [finiteStrictRootValue, hj]]
    exact finiteStrictRootValue_nonneg ha hcut m N i

theorem finiteStrictRootValue_below {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {c : ℝ} (hcut : a 0 < c) (m N : ℕ) : finiteStrictRootValue a m N 0 c < c := by
  by_cases hm : 0 < m
  · rw [finiteStrictRootValue, ite_eq_left hm, Nat.sub_zero]
    have hden : 0 < 2 * ((m : ℝ) + 1) * ((N : ℝ) + 1) := by positivity
    have hsmall : finiteRootPerturbationScale c (a 0) m N * (m : ℝ) < c - a 0 := by
      unfold finiteRootPerturbationScale
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hden).mpr
      have hd : 0 < c - a 0 := sub_pos.mpr hcut
      have hn : (1 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
      have hdm : (m : ℝ) < 2 * ((m : ℝ) + 1) * ((N : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [mul_lt_mul_of_pos_left hdm hd]
    linarith
  · simp only [finiteStrictRootValue, ite_eq_right hm]
    exact (ha 0).trans_lt hcut

theorem finiteStrictRootValue_tendsto {a : ℕ → ℝ} {m : ℕ}
    (hz : ∀ j, m ≤ j → a j = 0) (c : ℝ) (j : ℕ) :
    Tendsto (fun N => finiteStrictRootValue a m N j c) atTop (𝓝 (a j)) := by
  by_cases hj : j < m
  · have h := (finiteRootPerturbationScale_tendsto_zero c (a 0) m).mul_const ((m - j : ℕ) : ℝ)
    simpa only [finiteStrictRootValue, ite_eq_left hj, zero_mul, add_zero] using tendsto_const_nhds.add h
  · simp only [finiteStrictRootValue, ite_eq_right hj, hz j (Nat.le_of_not_gt hj)]
    exact tendsto_const_nhds

/-- The strict root perturbation has precisely the prescribed positive support. -/
theorem finiteStrictRootValue_positive_iff {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {c : ℝ} (hcut : a 0 < c) (m N j : ℕ) :
    0 < finiteStrictRootValue a m N j c ↔ j < m := by
  constructor
  · intro hp
    by_contra hj
    simp only [finiteStrictRootValue, ite_eq_right hj, lt_self_iff_false] at hp
  · exact finiteStrictRootValue_pos ha hcut

/-- Every zero beyond the original positive support is an actual zero value. -/
theorem InnerRoots.value_eq_zero_of_card_le {b : ℝ} (a : InnerRoots b) {j : ℕ}
    (hj : a.indices.card ≤ j) : a.value j = 0 :=
  le_antisymm (le_of_not_gt (fun h => (Nat.not_lt_of_ge hj) ((a.positive_iff_lt_card j).mp h)))
    (a.nonneg j)

/-- Strict finite inner-root data, absorbing every zero atom on the positive
side while preserving the original total degree exactly. -/
def InnerRoots.strictify {b : ℝ} (a : InnerRoots b) (N : ℕ) : InnerRoots b where
  value j := finiteStrictRootValue a.value a.degree N j b
  nonneg := finiteStrictRootValue_nonneg a.nonneg a.belowCutoff a.degree N
  ordered := finiteStrictRootValue_antitone a.nonneg a.ordered a.belowCutoff a.degree N
  belowCutoff := finiteStrictRootValue_below a.nonneg a.belowCutoff a.degree N
  finitelyMany := (Set.finite_Iio a.degree).subset (fun j hj =>
    (finiteStrictRootValue_positive_iff a.nonneg a.belowCutoff a.degree N j).mp hj)
  zeroCount := 0

theorem InnerRoots.strictify_indices {b : ℝ} (a : InnerRoots b) (N : ℕ) :
    (a.strictify N).indices = range a.degree := by
  ext j
  simp only [InnerRoots.indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_range]
  exact finiteStrictRootValue_positive_iff a.nonneg a.belowCutoff a.degree N j

theorem InnerRoots.strictify_degree {b : ℝ} (a : InnerRoots b) (N : ℕ) :
    (a.strictify N).degree = a.degree := by
  rw [InnerRoots.degree, a.strictify_indices]
  simp only [card_range, InnerRoots.strictify, add_zero]

theorem InnerRoots.strictify_tendsto {b : ℝ} (a : InnerRoots b) (j : ℕ) :
    Tendsto (fun N => (a.strictify N).value j) atTop (𝓝 (a.value j)) := by
  apply finiteStrictRootValue_tendsto
  intro k hk
  apply a.value_eq_zero_of_card_le
  exact (Nat.le_add_right a.indices.card a.zeroCount).trans hk

theorem InnerRoots.strictify_injective_positive {b : ℝ} (a : InnerRoots b) (N : ℕ)
    {i j : ℕ} (hi : i ∈ (a.strictify N).indices) (hj : j ∈ (a.strictify N).indices)
    (he : (a.strictify N).value i = (a.strictify N).value j) : i = j := by
  rw [a.strictify_indices, Finset.mem_range] at hi hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((finiteStrictRootValue_strict a.ordered a.belowCutoff hij hj).ne he.symm).elim
  · exact hij
  · exact ((finiteStrictRootValue_strict a.ordered a.belowCutoff hij hi).ne he).elim

/-- A finite reciprocal tail can be viewed as finite inner coordinates at
its reciprocal cutoff; this is solely a coordinate carrier. -/
def ReciprocalTail.asFiniteInner {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) : InnerRoots b⁻¹ where
  value := a.value
  nonneg := a.nonneg
  ordered := a.ordered
  belowCutoff := a.belowCutoff
  finitelyMany := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hz
    exact (Set.finite_Iio M).subset (fun j hj => by
      by_contra hn
      have he := hM j (Nat.le_of_not_gt hn)
      exact (ne_of_gt hj) he)
  zeroCount := 0

/-- Strict positive reciprocal perturbations keep the support cardinality,
vanish beyond it, and stay strictly inside the same reciprocal cutoff. -/
def ReciprocalTail.strictify {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (N : ℕ) : ReciprocalTail b where
  value := ((a.asFiniteInner hz).strictify N).value
  nonneg := ((a.asFiniteInner hz).strictify N).nonneg
  ordered := ((a.asFiniteInner hz).strictify N).ordered
  belowCutoff := ((a.asFiniteInner hz).strictify N).belowCutoff
  squareSummable := by
    apply summable_of_ne_finset_zero (s := range (a.asFiniteInner hz).degree)
    intro j hj
    have hj' : ¬j < (a.asFiniteInner hz).degree := by simpa only [Finset.mem_range] using hj
    change (finiteStrictRootValue a.value (a.asFiniteInner hz).degree N j b⁻¹) ^ 2 = 0
    rw [finiteStrictRootValue, ite_eq_right hj']
    simp

theorem ReciprocalTail.strictify_eventually_zero {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (N : ℕ) :
    ∀ᶠ j in atTop, (a.strictify hz N).value j = 0 := by
  filter_upwards [eventually_ge_atTop (a.asFiniteInner hz).degree] with j hj
  change finiteStrictRootValue a.value (a.asFiniteInner hz).degree N j b⁻¹ = 0
  exact ite_eq_right (Nat.not_lt_of_ge hj)

theorem ReciprocalTail.strictify_tendsto {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (j : ℕ) :
    Tendsto (fun N => (a.strictify hz N).value j) atTop (𝓝 (a.value j)) :=
  (a.asFiniteInner hz).strictify_tendsto j

/-- The padded strict reciprocal sequence is identically zero after its fixed degree. -/
theorem ReciprocalTail.strictify_value_eq_zero {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (N : ℕ) {j : ℕ}
    (hj : (a.asFiniteInner hz).degree ≤ j) : (a.strictify hz N).value j = 0 := by
  change finiteStrictRootValue a.value (a.asFiniteInner hz).degree N j b⁻¹ = 0
  exact ite_eq_right (Nat.not_lt_of_ge hj)

/-- Fixed-support scalar sums converge under strict finite reciprocal perturbation. -/
theorem ReciprocalTail.strictify_tsum_tendsto {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) :
    Tendsto (fun N => ∑' j, f ((a.strictify hz N).value j)) atTop (𝓝 (∑' j, f (a.value j))) := by
  let m := (a.asFiniteInner hz).degree
  have hold (j : ℕ) (hj : j ∉ range m) : a.value j = 0 := by
    apply (a.asFiniteInner hz).value_eq_zero_of_card_le
    have hm : (a.asFiniteInner hz).indices.card ≤ m := Nat.le_add_right _ _
    exact hm.trans (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj))
  have hnew (N j : ℕ) (hj : j ∉ range m) : (a.strictify hz N).value j = 0 :=
    a.strictify_value_eq_zero hz N (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj))
  have he (N : ℕ) : (∑' j, f ((a.strictify hz N).value j)) =
      ∑ j ∈ range m, f ((a.strictify hz N).value j) :=
    tsum_eq_sum (fun j hj => by rw [hnew N j hj, hf0])
  have he0 : (∑' j, f (a.value j)) = ∑ j ∈ range m, f (a.value j) :=
    tsum_eq_sum (fun j hj => by rw [hold j hj, hf0])
  simp_rw [he, he0]
  exact tendsto_finsetSum _ (fun j hj => hf.continuousAt.tendsto.comp (a.strictify_tendsto hz j))

/-- Strict finite root data with their actual unshifted reciprocal parameter. -/
def ExtendedInitial.strictifyFinite {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) : ExtendedInitial b where
  posTail := v.posTail.strictify hp N
  negTail := v.negTail.strictify hn N
  posInner := v.posInner.strictify N
  negInner := v.negInner.strictify N
  zeroConvention := rfl
  gamma1 := (∑' j, (v.posTail.strictify hp N).value j) - ∑' j, (v.negTail.strictify hn N).value j
  delta := (∑' j, (v.posTail.strictify hp N).value j ^ 2) + ∑' j, (v.negTail.strictify hn N).value j ^ 2
  squareBound := le_rfl

theorem ExtendedInitial.strictifyFinite_eventually_zero {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) :
    (∀ᶠ j in atTop, (v.strictifyFinite hp hn N).posTail.value j = 0) ∧
      ∀ᶠ j in atTop, (v.strictifyFinite hp hn N).negTail.value j = 0 :=
  ⟨v.posTail.strictify_eventually_zero hp N, v.negTail.strictify_eventually_zero hn N⟩

theorem ExtendedInitial.strictifyFinite_gamma2 {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) :
    (v.strictifyFinite hp hn N).gamma2 = 0 := by
  simp only [ExtendedInitial.gamma2, ExtendedInitial.tailSquares, ExtendedInitial.strictifyFinite, sub_self]

/-- Every strictified finite parameter is exactly natural for its own actual root configuration. -/
theorem ExtendedInitial.strictifyFinite_naturalData {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) :
    NaturalData (v.strictifyFinite hp hn N).rootConfiguration (v.strictifyFinite hp hn N) := by
  have hb : 0 < b := (v.posInner.nonneg 0).trans_lt v.posInner.belowCutoff
  let w := v.strictifyFinite hp hn N
  obtain ⟨hpN, hnN⟩ := v.strictifyFinite_eventually_zero hp hn N
  refine ⟨w.rootConfiguration_cutoff hb, w.squareTail_rootConfiguration_lt_top hb,
    ⟨rfl, rfl, v.strictifyFinite_gamma2 hp hn N⟩, ?_⟩
  exact w.tendsto_reciprocalPartial_rootConfiguration hb hpN hnN



theorem ExtendedInitial.strictifyFinite_converges {b : ℝ} (v : ExtendedInitial b)
    (ξ : Configuration) (hNat : NaturalData ξ v) (hfin : IsFiniteMeasure ξ.mass)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    ExtendedInitial.Converges (v.strictifyFinite hp hn) v := by
  refine ⟨v.posTail.strictify_tendsto hp, v.negTail.strictify_tendsto hn,
    v.posInner.strictify_tendsto, v.negInner.strictify_tendsto, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun N =>
      ⟨v.posInner.strictify_degree N, v.negInner.strictify_degree N⟩
  · have hP := v.posTail.strictify_tsum_tendsto hp id continuous_id rfl
    have hN := v.negTail.strictify_tsum_tendsto hn id continuous_id rfl
    have hg := v.gamma1_eq_signed_sum_of_naturalData ξ hNat hfin
    simpa only [id_eq, hg, ExtendedInitial.strictifyFinite] using hP.sub hN
  · have hP := v.posTail.strictify_tsum_tendsto hp (fun x => x ^ 2) (by fun_prop) (by norm_num)
    have hN := v.negTail.strictify_tsum_tendsto hn (fun x => x ^ 2) (by fun_prop) (by norm_num)
    have hd : v.delta = v.tailSquares := by
      have h := hNat.2.2.1.2.2
      change v.delta - v.tailSquares = 0 at h
      exact sub_eq_zero.mp h
    simpa only [hd, ExtendedInitial.tailSquares, ExtendedInitial.strictifyFinite] using hP.add hN

end
end InfiniteDyson
