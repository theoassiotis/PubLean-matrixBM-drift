module

public import InfiniteDyson.CanonicalProducts
public import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proposition 2.15 of Assiotis–Li, arXiv:2609.26386v1.
The product of the Gaussian and the two tails is written with the total
square coordinate as in `OV.ParameterFunctions`. The two finite factors
retain their total degrees when positive roots merge into zero.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators Topology

namespace InfiniteDyson

noncomputable section

private theorem InnerRoots.indices_eq_range {b : ℝ} (a : InnerRoots b) :
    a.indices = range a.indices.card := by
  have hmem (i : ℕ) : i ∈ a.indices ↔ 0 < a.value i := by
    simp [InnerRoots.indices]
  by_cases hs : a.indices.Nonempty
  · let m := a.indices.max' hs
    have hm : m ∈ a.indices := max'_mem _ _
    have hrange : a.indices = range (m + 1) := by
      ext i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun hi => le_max' _ _ hi,
        fun hi => (hmem i).2 ((hmem m).1 hm |>.trans_le (a.ordered hi))⟩
    conv_rhs => rw [hrange, card_range]
    exact hrange
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private theorem InnerRoots.value_eq_zero_of_card_le {b : ℝ} (a : InnerRoots b)
    {i : ℕ} (hi : a.indices.card ≤ i) : a.value i = 0 := by
  have hmem : i ∉ a.indices := by
    rw [a.indices_eq_range, Finset.mem_range]
    exact Nat.not_lt.mpr hi
  rw [InnerRoots.indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
  exact le_antisymm (le_of_not_gt hmem) (a.nonneg i)

private def innerFactor {b : ℝ} (a : InnerRoots b) (sign : ℝ) (z : ℂ) : ℂ :=
  z ^ a.zeroCount * ∏ j ∈ a.indices, (z - ((sign * a.value j : ℝ) : ℂ))

/-- The padded inner product absorbs factors for roots that become zero. -/
private theorem innerFactor_eq_prod_range {b : ℝ} (a : InnerRoots b) (sign : ℝ) (z : ℂ) :
    innerFactor a sign z =
      ∏ j ∈ range a.degree, (z - ((sign * a.value j : ℝ) : ℂ)) := by
  unfold innerFactor InnerRoots.degree
  rw [Finset.prod_range_add]
  have htail : (∏ j ∈ range a.zeroCount,
      (z - ((sign * a.value (a.indices.card + j) : ℝ) : ℂ))) = z ^ a.zeroCount := by
    rw [Finset.prod_congr rfl (fun j _ => ?_), Finset.prod_const, Finset.card_range]
    rw [a.value_eq_zero_of_card_le (Nat.le_add_right _ _)]
    simp
  rw [htail, ← a.indices_eq_range, mul_comm]

private theorem continuous_parameter_locallyUniformly {A : Type*} [TopologicalSpace A]
    {f : A → ℂ → ℂ} (hf : Continuous (fun p : A × ℂ => f p.1 p.2))
    {a : ℕ → A} {u : A} (ha : Tendsto a atTop (𝓝 u)) :
    TendstoLocallyUniformlyOn (fun n => f (a n)) (f u) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (p : A) : C(K, ℂ) :=
    ⟨fun z => f p z, hf.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp (hF.continuousAt.tendsto.comp ha)

private theorem innerFactor_tendsto {b : ℝ} {a : ℕ → InnerRoots b} {v : InnerRoots b}
    (h : ∀ j, Tendsto (fun n => (a n).value j) atTop (𝓝 (v.value j)))
    (hdegree : ∀ᶠ n in atTop, (a n).degree = v.degree) (sign : ℝ) :
    TendstoLocallyUniformlyOn (fun n z => innerFactor (a n) sign z)
      (innerFactor v sign) atTop univ := by
  let f (c : ℕ → ℝ) (z : ℂ) :=
    ∏ j ∈ range v.degree, (z - ((sign * c j : ℝ) : ℂ))
  have hf : Continuous (fun p : (ℕ → ℝ) × ℂ => f p.1 p.2) := by
    dsimp only [f]
    fun_prop
  apply ((continuous_parameter_locallyUniformly hf (tendsto_pi_nhds.mpr h)).congr_inseparable ?_).congr_right ?_
  · filter_upwards [hdegree] with n hn z _
    apply Inseparable.of_eq
    rw [innerFactor_eq_prod_range, hn]
  · intro z _
    exact (innerFactor_eq_prod_range v sign z).symm

private theorem ReciprocalTail.sq_rank_le {b : ℝ} (a : ReciprocalTail b) (i : ℕ) :
    ((i : ℝ) + 1) * a.value i ^ 2 ≤ ∑' j, a.value j ^ 2 := by
  calc
    _ = ∑ j ∈ range (i + 1), a.value i ^ 2 := by simp
    _ ≤ ∑ j ∈ range (i + 1), a.value j ^ 2 := by
      apply sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ (a.nonneg _) (a.ordered (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 2
    _ ≤ _ := a.squareSummable.sum_le_tsum _ (fun j _ => sq_nonneg (a.value j))

private theorem ExtendedInitial.pos_sq_rank_le {b : ℝ} (v : ExtendedInitial b) (i : ℕ) :
    ((i : ℝ) + 1) * v.posTail.value i ^ 2 ≤ v.delta := by
  have h := v.posTail.sq_rank_le i
  have hn : 0 ≤ ∑' j, v.negTail.value j ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  linarith [v.squareBound]

private theorem ExtendedInitial.neg_sq_rank_le {b : ℝ} (v : ExtendedInitial b) (i : ℕ) :
    ((i : ℝ) + 1) * v.negTail.value i ^ 2 ≤ v.delta := by
  have h := v.negTail.sq_rank_le i
  have hp : 0 ≤ ∑' j, v.posTail.value j ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  linarith [v.squareBound]

private theorem ExtendedInitial.canonical_eq_quadraticProducts {b : ℝ} (v : ExtendedInitial b)
    (z : ℂ) :
    v.canonical z =
      Complex.exp (-(v.gamma1 : ℂ) * z - (v.delta : ℂ) * z ^ 2 / 2) *
        innerFactor v.posInner 1 z * innerFactor v.negInner (-1) z *
        quadraticProduct v.posTail.value z * quadraticProduct (fun i => -v.negTail.value i) z := by
  have hneg : Summable (fun i => (-v.negTail.value i) ^ 2) := by
    simpa only [neg_sq] using v.negTail.squareSummable
  rw [quadraticProduct_eq_genusOneProduct v.posTail.squareSummable,
    quadraticProduct_eq_genusOneProduct hneg]
  simp only [neg_sq]
  have he :
      Complex.exp (-(v.gamma1 : ℂ) * z - (v.delta : ℂ) * z ^ 2 / 2) *
        Complex.exp (z ^ 2 / 2 * (↑(∑' j, v.posTail.value j ^ 2) : ℂ)) *
        Complex.exp (z ^ 2 / 2 * (↑(∑' j, v.negTail.value j ^ 2) : ℂ)) =
      Complex.exp (-(v.gamma1 : ℂ) * z - (v.gamma2 : ℂ) * z ^ 2 / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ExtendedInitial.gamma2,
      ExtendedInitial.tailSquares, Complex.ofReal_sub, Complex.ofReal_add]
    congr 1
    ring
  unfold ExtendedInitial.canonical innerFactor genusOneProduct
  rw [← he]
  simp only [one_mul, neg_mul, Complex.ofReal_neg, mul_neg, sub_neg_eq_add, pow_add]
  ring

private theorem quadraticProduct_entire {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2)) :
    Differentiable ℂ (quadraticProduct a) := by
  have he : quadraticProduct a = fun z => genusOneProduct a z *
      Complex.exp (z ^ 2 / 2 * (↑(∑' i, (a i) ^ 2) : ℂ)) :=
    funext (quadraticProduct_eq_genusOneProduct ha)
  rw [he]
  exact (genusOneProduct_entire ha).mul (by fun_prop)

private theorem innerFactor_entire {b : ℝ} (v : InnerRoots b) (sign : ℝ) :
    Differentiable ℂ (innerFactor v sign) := by
  unfold innerFactor
  fun_prop

/-- The function in (2.4) is entire, including when the root measure has multiplicities. -/
theorem ExtendedInitial.canonical_entire {b : ℝ} (v : ExtendedInitial b) :
    Differentiable ℂ v.canonical := by
  have hn : Summable (fun i => (-v.negTail.value i) ^ 2) := by
    simpa only [neg_sq] using v.negTail.squareSummable
  rw [funext (v.canonical_eq_quadraticProducts)]
  have hG : Differentiable ℂ
      (fun z => Complex.exp (-(v.gamma1 : ℂ) * z - (v.delta : ℂ) * z ^ 2 / 2)) := by fun_prop
  exact (((hG.mul (innerFactor_entire v.posInner 1)).mul (innerFactor_entire v.negInner (-1))).mul
      (quadraticProduct_entire v.posTail.squareSummable)).mul (quadraticProduct_entire hn)

/-- Proposition 2.15. The total square parameter is the convergent coordinate. -/
theorem canonical_continuity {b : ℝ} (_hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) :
    TendstoLocallyUniformly (fun n => (u n).canonical) v.canonical atTop := by
  obtain ⟨hpos, hneg, hinPos, hinNeg, hdegree, hgamma, hdelta⟩ := h
  have hposSq : 0 ≤ ∑' j, v.posTail.value j ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hnegSq : 0 ≤ ∑' j, v.negTail.value j ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hC : 0 ≤ v.delta + 1 := by linarith [v.squareBound]
  have hbound := hdelta.eventually_le_const (lt_add_one _)
  have hQpos : TendstoLocallyUniformlyOn (fun n => quadraticProduct (u n).posTail.value)
      (quadraticProduct v.posTail.value) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    exact quadraticProduct_tendstoUniformlyOn hC hpos
      (hbound.mono fun n hn i => ((u n).pos_sq_rank_le i).trans hn) hK
  have hQneg : TendstoLocallyUniformlyOn (fun n => quadraticProduct (fun i => -(u n).negTail.value i))
      (quadraticProduct (fun i => -v.negTail.value i)) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    apply quadraticProduct_tendstoUniformlyOn hC (fun i => (hneg i).neg) _ hK
    filter_upwards [hbound] with n hn i
    simpa only [neg_sq] using ((u n).neg_sq_rank_le i).trans hn
  have hG := continuous_parameter_locallyUniformly
    (f := fun (p : ℝ × ℝ) (z : ℂ) => Complex.exp (-(p.1 : ℂ) * z - (p.2 : ℂ) * z ^ 2 / 2))
    (by fun_prop) (hgamma.prodMk_nhds hdelta)
  have hIpos := innerFactor_tendsto hinPos (hdegree.mono fun _ h => h.1) 1
  have hIneg := innerFactor_tendsto hinNeg (hdegree.mono fun _ h => h.2) (-1)
  have hGcts : ContinuousOn
      (fun z : ℂ => Complex.exp (-(v.gamma1 : ℂ) * z - (v.delta : ℂ) * z ^ 2 / 2)) univ :=
    (by fun_prop : Continuous _).continuousOn
  have hIposCts := (innerFactor_entire v.posInner 1).continuous.continuousOn (s := univ)
  have hInegCts := (innerFactor_entire v.negInner (-1)).continuous.continuousOn (s := univ)
  have hQposCts := (quadraticProduct_entire v.posTail.squareSummable).continuous.continuousOn (s := univ)
  have hn : Summable (fun i => (-v.negTail.value i) ^ 2) := by
    simpa only [neg_sq] using v.negTail.squareSummable
  have hQnegCts := (quadraticProduct_entire hn).continuous.continuousOn (s := univ)
  have hGIpos := hG.fun_mul₀ hIpos hGcts hIposCts
  have hGI := hGIpos.fun_mul₀ hIneg (hGcts.mul hIposCts) hInegCts
  have hGIP := hGI.fun_mul₀ hQpos ((hGcts.mul hIposCts).mul hInegCts) hQposCts
  have hprod := hGIP.fun_mul₀ hQneg (((hGcts.mul hIposCts).mul hInegCts).mul hQposCts) hQnegCts
  apply tendstoLocallyUniformlyOn_univ.mp ((hprod.congr ?_).congr_right ?_)
  · intro n z _
    exact ((u n).canonical_eq_quadraticProducts z).symm
  · intro z _
    exact (v.canonical_eq_quadraticProducts z).symm

end
end InfiniteDyson
