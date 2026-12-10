module

public import MatrixBMDrift.BesselEntranceNormalization
public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import Mathlib.Data.Finset.Sort

/-!
# Clusterwise approximation of literal confluent alternants

The receiving InterlacingDiffusions library supplies the scalar barycentric
confluence theorem. Here each equal-node cluster of an arbitrary target row
gets its own triangular row transform; its determinant removes precisely the
within-cluster Vandermonde factors.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Filter Matrix

namespace MatrixBMDrift.CompactHaarSchur

/-- A positive strict perturbation of a nonnegative monotone row. -/
def strictRowApproximation {n : ℕ} (x : Row n) (ε : ℝ) : Row n :=
  fun i => x i + ε * ((i.val : ℝ) + 1)

theorem strictRowApproximation_strictMono {n : ℕ} (x : Row n) (hx : Monotone x)
    {ε : ℝ} (hε : 0 < ε) : StrictMono (strictRowApproximation x ε) := by
  intro i j hij
  exact add_lt_add_of_le_of_lt (hx hij.le)
    (mul_lt_mul_of_pos_left (by exact_mod_cast (Nat.add_lt_add_right hij 1)) hε)

theorem strictRowApproximation_pos {n : ℕ} (x : Row n) (hx : ∀ i, 0 ≤ x i)
    {ε : ℝ} (hε : 0 < ε) (i : Fin n) : 0 < strictRowApproximation x ε i := by
  exact add_pos_of_nonneg_of_pos (hx i) (mul_pos hε (by positivity))

theorem tendsto_strictRowApproximation {n : ℕ} (x : Row n) :
    Tendsto (strictRowApproximation x) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h : Continuous (fun ε : ℝ => x i + ε * ((i.val : ℝ) + 1)) := by fun_prop
  simpa only [strictRowApproximation, zero_mul, add_zero] using
    (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- The earlier coordinates in the target's equal-node cluster, including the current one. -/
def equalClusterPrefix {n : ℕ} (x : Row n) (i : Fin n) : Finset (Fin n) :=
  (Finset.Iic i).filter (fun j => x j = x i)

theorem equalClusterPrefix_card {n : ℕ} (x : Row n) (i : Fin n) :
    (equalClusterPrefix x i).card = confluenceOrder x i + 1 := by
  classical
  have he : equalClusterPrefix x i =
      insert i (Finset.univ.filter fun j => j < i ∧ x j = x i) := by
    ext j
    simp only [equalClusterPrefix, Finset.mem_filter, Finset.mem_Iic,
      Finset.mem_insert, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hji, hx⟩
      rcases lt_or_eq_of_le hji with hlt | rfl
      · exact Or.inr ⟨hlt, hx⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hlt, hx⟩)
      · exact ⟨le_rfl, rfl⟩
      · exact ⟨hlt.le, hx⟩
  rw [he, Finset.card_insert_of_notMem (by simp)]
  rfl

/-- The increasing enumeration of one equal-node cluster prefix. -/
def equalClusterPrefixEmbedding {n : ℕ} (x : Row n) (i : Fin n) :
    Fin (confluenceOrder x i + 1) ↪o Fin n :=
  (equalClusterPrefix x i).orderEmbOfFin (equalClusterPrefix_card x i)

theorem map_equalClusterPrefixEmbedding {n : ℕ} (x : Row n) (i : Fin n) :
    Finset.univ.map (equalClusterPrefixEmbedding x i).toEmbedding = equalClusterPrefix x i :=
  Finset.map_orderEmbOfFin_univ _ _

theorem equalClusterPrefixEmbedding_mem {n : ℕ} (x : Row n) (i : Fin n)
    (a : Fin (confluenceOrder x i + 1)) :
    equalClusterPrefixEmbedding x i a ≤ i ∧ x (equalClusterPrefixEmbedding x i a) = x i := by
  have h := Finset.orderEmbOfFin_mem (equalClusterPrefix x i) (equalClusterPrefix_card x i) a
  simpa only [equalClusterPrefixEmbedding, equalClusterPrefix, Finset.mem_filter, Finset.mem_Iic] using h

/-- Barycentric divided differences within the target's equal-node clusters. -/
def clusterRowTransform {n : ℕ} (x z : Row n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ∈ equalClusterPrefix x i then
    (∏ k ∈ (equalClusterPrefix x i).erase j, (z j - z k))⁻¹ else 0

/-- The within-cluster Vandermonde factors of a nearby row. -/
def withinClusterVandermonde {n : ℕ} (x z : Row n) : ℝ :=
  ∏ i : Fin n, ∏ k ∈ (equalClusterPrefix x i).erase i, (z i - z k)

/-- The cross-cluster Vandermonde factors of a nearby row. -/
def crossClusterVandermonde {n : ℕ} (x z : Row n) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j ∧ x i ≠ x j then z j - z i else 1

theorem det_clusterRowTransform {n : ℕ} (x z : Row n) :
    (clusterRowTransform x z).det = (withinClusterVandermonde x z)⁻¹ := by
  classical
  have htri : (clusterRowTransform x z).IsLowerTriangular := by
    intro i j hij
    have hn : j ∉ equalClusterPrefix x i := by
      simp only [equalClusterPrefix, Finset.mem_filter, Finset.mem_Iic, not_and]
      exact fun hji => False.elim (not_le_of_gt hij hji)
    simp only [clusterRowTransform, Matrix.of_apply, ite_eq_right hn]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [clusterRowTransform, Matrix.of_apply, equalClusterPrefix, Finset.mem_filter,
    Finset.mem_Iic, le_refl, and_self, ite_true, withinClusterVandermonde, Finset.prod_inv_distrib]

/-- The cluster transform computes precisely the existing scalar barycentric formula. -/
theorem clusterRowTransform_mul_apply {n : ℕ} (x z : Row n)
    (g : Fin n → ℝ → ℝ) (i j : Fin n) :
    (clusterRowTransform x z * Matrix.of (fun a b => g b (z a))) i j =
      InterlacingDiffusions.barycentricDividedDifference
        (z ∘ equalClusterPrefixEmbedding x i) (g j) := by
  classical
  rw [Matrix.mul_apply]
  simp only [clusterRowTransform, Matrix.of_apply]
  let summand (a : Fin n) :=
    (if a ∈ equalClusterPrefix x i then
      (∏ l ∈ (equalClusterPrefix x i).erase a, (z a - z l))⁻¹ else 0) * g j (z a)
  change ∑ a, summand a = _
  rw [← Finset.sum_subset (Finset.subset_univ (equalClusterPrefix x i))
    (fun a _ ha => by simp [summand, ha])]
  rw [← map_equalClusterPrefixEmbedding x i, Finset.sum_map]
  unfold InterlacingDiffusions.barycentricDividedDifference
  apply Finset.sum_congr rfl
  intro a _
  have ham : (equalClusterPrefixEmbedding x i).toEmbedding a ∈ equalClusterPrefix x i := by
    rw [← map_equalClusterPrefixEmbedding x i]
    exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
  dsimp only [summand]
  rw [ite_eq_left ham, ← map_equalClusterPrefixEmbedding x i, ← Finset.map_erase, Finset.prod_map]
  simp only [Function.comp_apply, RelEmbedding.coe_toEmbedding, div_eq_mul_inv, mul_comm]

/-- The divided-difference rows converge to the literal divided jets at an arbitrary target row. -/
theorem tendsto_clusterRowTransform_mul {n : ℕ} (x : Row n) (g : Fin n → ℝ → ℝ)
    (hg : ∀ i j, ContDiffAt ℝ (confluenceOrder x i) (g j) (x i)) :
    Tendsto (fun z : Row n => clusterRowTransform x z * Matrix.of (fun a b => g b (z a)))
      (𝓝[{z : Row n | StrictMono z}] x)
      (𝓝 (Matrix.of fun i j => dividedDerivative (confluenceOrder x i) (g j) (x i))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hz : Tendsto (fun z : Row n => z ∘ equalClusterPrefixEmbedding x i)
      (𝓝[{z : Row n | StrictMono z}] x) (𝓝 (fun _ => x i)) := by
    apply tendsto_pi_nhds.mpr
    intro a
    have h := ((continuous_apply (equalClusterPrefixEmbedding x i a)).continuousAt (x := x)).tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := {z : Row n | StrictMono z}))
    simpa only [Function.comp_apply, (equalClusterPrefixEmbedding_mem x i a).2] using h
  have hs : ∀ᶠ z : Row n in 𝓝[{z : Row n | StrictMono z}] x,
      StrictMono (z ∘ equalClusterPrefixEmbedding x i) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hz.comp (equalClusterPrefixEmbedding x i).strictMono
  simpa only [clusterRowTransform_mul_apply, dividedDerivative, Matrix.of_apply] using
    InterlacingDiffusions.tendsto_barycentricDividedDifference_of_tendsto (hg i j)
      (fun z => z ∘ equalClusterPrefixEmbedding x i) hz hs

/-- A within-cluster factor occurs exactly once for each earlier equal target coordinate. -/
theorem withinClusterVandermonde_eq_prod {n : ℕ} (x z : Row n) :
    withinClusterVandermonde x z =
      ∏ i : Fin n, ∏ j : Fin n, if i < j ∧ x i = x j then z j - z i else 1 := by
  classical
  have hs (i : Fin n) : (equalClusterPrefix x i).erase i =
      Finset.univ.filter (fun k => k < i ∧ x k = x i) := by
    ext k
    simp only [Finset.mem_erase, equalClusterPrefix, Finset.mem_filter,
      Finset.mem_Iic, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hle, heq⟩
      exact ⟨lt_of_le_of_ne hle hne, heq⟩
    · rintro ⟨hlt, heq⟩
      exact ⟨hlt.ne, hlt.le, heq⟩
  unfold withinClusterVandermonde
  simp_rw [hs, Finset.prod_filter]
  rw [Finset.prod_comm]

/-- The cross-cluster and within-cluster factors partition the complete Vandermonde. -/
theorem within_mul_crossClusterVandermonde {n : ℕ} (x z : Row n) :
    withinClusterVandermonde x z * crossClusterVandermonde x z =
      (Matrix.vandermonde z).det := by
  classical
  have hv : (Matrix.vandermonde z).det =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then z j - z i else 1 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  rw [hv, withinClusterVandermonde_eq_prod]
  unfold crossClusterVandermonde
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j <;> by_cases heq : x i = x j <;> simp [hij, heq]

@[simp]
theorem crossClusterVandermonde_self {n : ℕ} (x : Row n) :
    crossClusterVandermonde x x = crossBlockVandermonde x := rfl

theorem continuous_crossClusterVandermonde {n : ℕ} (x : Row n) :
    Continuous (crossClusterVandermonde x) := by
  classical
  unfold crossClusterVandermonde
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  by_cases h : i < j ∧ x i ≠ x j
  · simp only [ite_eq_left h]
    fun_prop
  · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : Row n => (1 : ℝ)))

/-- The block row transform leaves only the nonvanishing cross-cluster denominator. -/
theorem clusterRowTransform_det_quotient {n : ℕ} (x z : Row n)
    (g : Fin n → ℝ → ℝ) :
    (clusterRowTransform x z * Matrix.of (fun i j => g j (z i))).det /
      crossClusterVandermonde x z =
        (Matrix.of fun i j => g j (z i)).det / (Matrix.vandermonde z).det := by
  rw [Matrix.det_mul, det_clusterRowTransform, ← within_mul_crossClusterVandermonde x z]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- At distinct nodes the full Vandermonde equals the repository's cross-block convention. -/
theorem det_vandermonde_eq_crossBlock_of_injective {n : ℕ} (z : Row n)
    (hz : Function.Injective z) :
    (Matrix.vandermonde z).det = crossBlockVandermonde z := by
  change (Matrix.of fun i (j : Fin n) => z i ^ j.val).det = _
  simpa only [confluenceOrder_eq_zero_of_injective hz, dividedDerivative_zero] using
    det_dividedDerivative_monomials z

/-- Exact extension of the ordinary strict-node quotient to the literal confluent jets
at any target row. The scalar C^r hypotheses use precisely the target jet orders. -/
theorem tendsto_singleAlternant_of_strict {n : ℕ} (x : Row n) (g : Fin n → ℝ → ℝ)
    (hg : ∀ i j, ContDiffAt ℝ (confluenceOrder x i) (g j) (x i)) :
    Tendsto (singleAlternant g) (𝓝[{z : Row n | StrictMono z}] x)
      (𝓝 (singleAlternant g x)) := by
  have hm := tendsto_clusterRowTransform_mul x g hg
  have hd := (continuous_id.matrix_det.continuousAt.tendsto.comp hm).div
    ((continuous_crossClusterVandermonde x).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z : Row n | StrictMono z})))
    (show crossClusterVandermonde x x ≠ 0 from crossBlockVandermonde_ne_zero x)
  change Tendsto (fun z =>
    (clusterRowTransform x z * Matrix.of (fun i j => g j (z i))).det /
      crossClusterVandermonde x z) _ (𝓝 (singleAlternant g x)) at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [clusterRowTransform_det_quotient,
    det_vandermonde_eq_crossBlock_of_injective z hz.injective]
  simp only [singleAlternant, confluenceOrder_eq_zero_of_injective hz.injective,
    dividedDerivative_zero]

/-- A prescribed monotone target is approached by the explicit positive strict perturbations. -/
theorem tendsto_singleAlternant_strictRowApproximation {n : ℕ} (x : Row n)
    (hx : Monotone x) (g : Fin n → ℝ → ℝ)
    (hg : ∀ i j, ContDiffAt ℝ (confluenceOrder x i) (g j) (x i)) :
    Tendsto (fun ε => singleAlternant g (strictRowApproximation x ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (singleAlternant g x)) := by
  apply (tendsto_singleAlternant_of_strict x g hg).comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_strictRowApproximation x, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact strictRowApproximation_strictMono x hx hε

end MatrixBMDrift.CompactHaarSchur
