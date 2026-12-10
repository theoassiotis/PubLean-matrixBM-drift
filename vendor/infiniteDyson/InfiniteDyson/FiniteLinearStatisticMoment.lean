module

public import InfiniteDyson.FiniteIncrementHolderBound
public import InfiniteDyson.FiniteIncrementSubdeterminantExpansion
public import InfiniteDyson.FiniteIncrementDeterminantalExpansion

/-! Summation over the selected coordinates in the proof of Lemma 4.7. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal CompactlySupported

namespace InfiniteDyson

theorem finiteIncrementMultiplicity_le {q n : ℕ} (f : Fin q → Fin n) (j : Fin n) :
    finiteIncrementMultiplicity f j ≤ q := by
  simpa only [finiteIncrementMultiplicity, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card (Finset.filter_subset (fun k => f k = j) Finset.univ)

private theorem exists_composition_bound (q : ℕ) (U : (n : ℕ) → (Fin n → ℕ) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), n ≤ q → ∀ p : Fin n → ℕ,
      (∀ j, p j ≤ q) → U n p ≤ C := by
  let I := Σ n : Fin (q + 1), Fin n.val → Fin (q + 1)
  let V (i : I) : ℝ := max 0 (U i.1.val (fun j => (i.2 j).val))
  refine ⟨∑ i : I, V i, Finset.sum_nonneg (fun i _ => le_max_left _ _), ?_⟩
  intro n hn p hp
  let i : I := ⟨⟨n, by omega⟩, fun j => ⟨p j, Nat.lt_succ_of_le (hp j)⟩⟩
  have hVi : U n p ≤ V i := le_max_right _ _
  have hVn (j : I) (_ : j ∈ Finset.univ) : 0 ≤ V j := le_max_left _ _
  exact hVi.trans (Finset.single_le_sum hVn (Finset.mem_univ i))

/-- Summing over tuples is controlled by a power of the Gaussian root mass.
The finite fibre counting justifies the change of the exponent by 1/q. -/
theorem sum_exp_selectedSquares_le_rootPower {q n : ℕ} (hq : 0 < q)
    (x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ f : Fin q → Fin n, Real.exp (-c * ∑ j ∈ finiteIncrementSelectedSet f, (x j) ^ 2)) ≤
      (∑ j, Real.exp (-(c / (q : ℝ)) * (x j) ^ 2)) ^ q := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  let g (j : Fin n) : ℝ := Real.exp (-(c / (q : ℝ)) * (x j) ^ 2)
  rw [Fintype.sum_pow g]
  apply Finset.sum_le_sum
  intro f _
  rw [Finset.mul_sum, Real.exp_sum]
  calc
    _ ≤ ∏ j ∈ finiteIncrementSelectedSet f, (g j) ^ finiteIncrementMultiplicity f j := by
      apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
      intro j _
      dsimp only [g]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hp : (finiteIncrementMultiplicity f j : ℝ) ≤ q := by
        exact_mod_cast finiteIncrementMultiplicity_le f j
      have hc' : 0 ≤ c / (q : ℝ) := div_nonneg hc hqR.le
      have hb := mul_le_mul_of_nonneg_right hp (mul_nonneg hc' (sq_nonneg (x j)))
      rw [show (q : ℝ) * (c / (q : ℝ) * (x j) ^ 2) = c * (x j) ^ 2 by
        field_simp] at hb
      linarith
    _ = _ := by
      simpa only [finiteIncrementMultiplicity, Finset.prod_const] using
        (Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := finiteIncrementSelectedSet f)
          (g := f) (fun k _ => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) g)

/-- Uniform summation of the reduced Brownian expectations. The resulting
constant uses a Gaussian root moment at one strictly positive exponent. -/
theorem BrownianFamily.exists_reducedIncrementSum_bound
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {F : Filtration Time mΩ} {H : Filtration Time mΨ}
    {B : Particles Ω} {W : Particles Ψ} (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    (T : Time) {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 0 < m) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧
    ∀ (L : ℝ≥0) (C : ℝ), 0 ≤ C → ∃ A : ℝ, 0 ≤ A ∧
    ∀ {n : ℕ} (ℓ k : Fin n → ℤ), Injective ℓ → Injective k →
    ∀ (x : Fin n → ℝ) (K : Set ℝ), MeasurableSet K → K ⊆ Icc (-R) R →
    ∀ (φ : ℝ → ℝ), LipschitzWith L φ → (∀ y ∉ K, φ y = 0) →
    ∀ (g : Fin n → ℂ → ℂ), (∀ j, Measurable (g j)) →
      (∀ j z, ‖g j z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + (x j) ^ 2))) →
    ∀ s t : Time, s ≤ t → t ≤ T →
      (∑ f : Fin (2 * m) → Fin n, ‖∫ a : Ω × Ψ,
        finiteIncrementTupleWeight (fun y => (φ y : ℂ)) s t f (fun j u => x j + B (ℓ j) u a.1) *
          (Matrix.of (fun i j : finiteIncrementSelectedSet f => g i
            (((x j + B (ℓ j) T a.1 : ℝ) : ℂ) + Complex.I * (W (k j) T a.2 : ℂ)))).det ∂P.prod Q‖) ≤
      A * ((t - s : Time) : ℝ) ^ m * (∑ j, Real.exp (-d * (x j) ^ 2)) ^ (2 * m) := by
  let q := 2 * m
  have hq : 0 < q := Nat.mul_pos (by decide) hm
  obtain ⟨η, c, hη, hc, hTerm⟩ := hB.exists_weightedInterpolationIncrement_bound hW T hR
  refine ⟨η, c / (q : ℝ), hη, div_pos hc (by exact_mod_cast hq), ?_⟩
  intro L C hC
  let U (n : ℕ) (p : Fin n → ℕ) : ℝ :=
    if hp : (∀ j, 0 < p j) ∧ (∑ j, p j) = q then
      Classical.choose (hTerm p hp.1 hp.2 L C hC) else 0
  obtain ⟨A, hA, hUb⟩ := exists_composition_bound q U
  refine ⟨A, hA, ?_⟩
  intro n ℓ k hℓ hk x K hK hKR φ hφ hzero g hg hbound s t hst ht
  let Δ := ((t - s : Time) : ℝ)
  let z (j : Fin n) (a : Ω × Ψ) : ℂ :=
    (((x j + B (ℓ j) T a.1 : ℝ) : ℂ) + Complex.I * (W (k j) T a.2 : ℂ))
  have hsingle (f : Fin q → Fin n) :
      ‖∫ a : Ω × Ψ,
        finiteIncrementTupleWeight (fun y => (φ y : ℂ)) s t f (fun j u => x j + B (ℓ j) u a.1) *
          (Matrix.of (fun i j : finiteIncrementSelectedSet f => g i (z j a))).det ∂P.prod Q‖ ≤
        A * Δ ^ m * Real.exp (-c * ∑ j ∈ finiteIncrementSelectedSet f, (x j) ^ 2) := by
    let S := finiteIncrementSelectedSet f
    let e := S.equivFin.symm
    let e' : Fin S.card → Fin n := Subtype.val ∘ e
    let p (j : Fin S.card) := finiteIncrementMultiplicity f (e' j)
    have hep : Injective e' := Subtype.val_injective.comp e.injective
    have hp (j : Fin S.card) : 0 < p j := finiteIncrementMultiplicity_pos f (e j)
    have hsum : ∑ j, p j = q := by
      calc
        _ = ∑ j : S, finiteIncrementMultiplicity f j := Equiv.sum_comp e _
        _ = ∑ j ∈ S, finiteIncrementMultiplicity f j := Finset.sum_coe_sort S _
        _ = _ := sum_finiteIncrementMultiplicity f
    have hn : S.card ≤ q := by
      calc
        _ = ∑ _ : Fin S.card, (1 : ℕ) := by simp
        _ ≤ ∑ j, p j := Finset.sum_le_sum fun j _ => hp j
        _ = _ := hsum
    have hU := hUb S.card hn p fun j => finiteIncrementMultiplicity_le f (e' j)
    have hterm := Classical.choose_spec (hTerm p hp hsum L C hC)
    have ht' := (hterm.2 (ℓ ∘ e') (k ∘ e') (hℓ.comp hep) (hk.comp hep) (x ∘ e') K hK hKR
      φ hφ hzero (g ∘ e') (fun j => hg (e' j)) (fun j => hbound (e' j)) s t hst ht).2
    have hcomp : (∀ j, 0 < p j) ∧ (∑ j, p j) = q := ⟨hp, hsum⟩
    rw [show Classical.choose (hTerm p hp hsum L C hC) = U S.card p by
      simp only [U, dite_eq_left hcomp]] at ht'
    have hsq : ∑ j : Fin S.card, (x (e' j)) ^ 2 = ∑ j ∈ S, (x j) ^ 2 :=
      (Equiv.sum_comp e (fun j : S => (x j) ^ 2)).trans (Finset.sum_coe_sort S (fun j => (x j) ^ 2))
    have hdet (a : Ω × Ψ) :
        (Matrix.of (fun i j : Fin S.card => g (e' i) (z (e' j) a))).det =
        (Matrix.of (fun i j : S => g i (z j a))).det :=
      Matrix.det_submatrix_equiv_self e (Matrix.of fun i j : S => g i (z j a))
    have hweight (a : Ω × Ψ) :
        finiteIncrementTupleWeight (fun y => (φ y : ℂ)) s t f (fun j u => x j + B (ℓ j) u a.1) =
          (↑(∏ j : Fin S.card,
            (φ (x (e' j) + B (ℓ (e' j)) t a.1) - φ (x (e' j) + B (ℓ (e' j)) s a.1)) ^ p j) : ℂ) := by
      rw [finiteIncrementTupleWeight_eq_prod_pow (fun y => (φ y : ℂ)) s t f
        (fun j u => x j + B (ℓ j) u a.1), Complex.ofReal_prod]
      simp_rw [Complex.ofReal_pow, Complex.ofReal_sub]
      rw [← Finset.prod_coe_sort S]
      exact (Equiv.prod_comp e (fun j : S =>
        ((φ (x j + B (ℓ j) t a.1) : ℂ) - (φ (x j + B (ℓ j) s a.1) : ℂ)) ^
          finiteIncrementMultiplicity f j)).symm
    simp_rw [hweight]
    exact (by
      have hv : ‖∫ a : Ω × Ψ, (↑(∏ j : Fin S.card,
          (φ (x (e' j) + B (ℓ (e' j)) t a.1) - φ (x (e' j) + B (ℓ (e' j)) s a.1)) ^ p j) : ℂ) *
          (Matrix.of (fun i j : S => g i (z j a))).det ∂P.prod Q‖ ≤
          U S.card p * Δ ^ m * Real.exp (-c * ∑ j ∈ S, (x j) ^ 2) := by
        change _ ≤ _ at ht'
        simpa only [Function.comp_apply, ← hdet, ← hsq, z, Δ] using ht'
      exact hv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU (by positivity [Δ])) (Real.exp_nonneg _)))
  calc
    _ ≤ ∑ f : Fin q → Fin n, A * Δ ^ m * Real.exp (-c *
        ∑ j ∈ finiteIncrementSelectedSet f, (x j) ^ 2) :=
      Finset.sum_le_sum fun f _ => hsingle f
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_selectedSquares_le_rootPower hq x hc.le)
        (by positivity [Δ])

/-- The finite linear statistic with the initial configuration fixed at zero. -/
def finiteSourceStatistic (η : Configuration) (φ : C_c(ℝ, ℝ)) (t : Time)
    (x : ℝ → Configuration) : ℝ :=
  if t = 0 then vagueTest φ η else vagueTest φ (x t)

/-- The finite moment estimate (4.15) for the literal determinantal law.
The growth constant and Gaussian root sum enter separately, so bounds
common to a family give a single moment constant for the whole family. -/
theorem exists_finiteSource_linearStatistic_evenMoment_bound
    (T : Time) (φ : C_c(ℝ, ℝ)) (hφ : ContDiff ℝ 1 φ) {m : ℕ} (hm : 0 < m) :
    ∃ η₀ d : ℝ, 0 < η₀ ∧ 0 < d ∧
    ∀ C : ℝ, 0 ≤ C → ∃ A : ℝ, 0 ≤ A ∧
      ∀ {n : ℕ} {I : Finset ℤ} {a : ℤ → ℝ}
        (e : Fin n ≃o I) (ha : StrictMonoOn a (↑I : Set ℤ))
        {b : ℝ} (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
        (hmass : ξ.mass = countingMeasure I a) (u : ExtendedInitial b) (r : ℝ)
        (hu : u.IsEmbedding ξ.mass r) {P : ConfigurationLaw}
        (hP : Determinantal u.times P (extendedKernel u))
        (hi : ∀ i, 0 < u.rootMeasure {a (e i)}),
      (∀ j z, ‖sourceRootInterpolation u (a (e j)) (hi j) z‖ ≤
        C * Real.exp (η₀ * (‖z‖ ^ 2 + (a (e j)) ^ 2))) →
      ∀ s t : Time, s ≤ t → t ≤ T →
        (∫ x, |finiteSourceStatistic ξ φ t x - finiteSourceStatistic ξ φ s x| ^ (2 * m) ∂P) ≤
          A * ((t - s : Time) : ℝ) ^ m * (∑ j, Real.exp (-d * (a (e j)) ^ 2)) ^ (2 * m) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_compactC1 φ hφ
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let K := tsupport (φ : ℝ → ℝ)
  have hKcompact : IsCompact K := φ.hasCompactSupport
  have hK : MeasurableSet K := hKcompact.measurableSet
  obtain ⟨R₀, hR₀⟩ := hKcompact.isBounded.subset_closedBall (0 : ℝ)
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hKR : K ⊆ Icc (-R) R := by
    have hr := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
    simpa only [Real.closedBall_eq_Icc, zero_sub, zero_add] using hr
  have hzero (y : ℝ) (hy : y ∉ K) : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
  let hB := scalarWienerLaw_countableBrownianFamily
  obtain ⟨η₀, d, hη₀, hd, hReduce⟩ :=
    hB.exists_reducedIncrementSum_bound hB T hR hm
  refine ⟨η₀, d, hη₀, hd, ?_⟩
  intro C hC
  obtain ⟨A, hA, hbound⟩ := hReduce L C hC
  refine ⟨A, hA, ?_⟩
  intro n I a e ha b v ξ hNat hmass u r hu P hP hi hSource s t hst ht
  rcases hst.lt_or_eq with hst | rfl
  · let ℓ (j : Fin n) : ℤ := j.val
    have hℓ : Injective ℓ := fun j k h => Fin.ext (Int.ofNat.inj h)
    have he := Determinantal.integral_increment_pow_eq_source_subdeterminants hB hB e ha v ξ
      hNat hmass u r hu hP hi ℓ ℓ hℓ hℓ s t T hst ht φ (max M 0) (le_max_right _ _)
      (fun z => (hM z).trans (le_max_left _ _)) (2 * m)
    have hin := hbound ℓ ℓ hℓ hℓ (fun j => a (e j)) K hK hKR φ hL hzero
      (fun j => sourceRootInterpolation u (a (e j)) (hi j))
      (fun j => (continuous_sourceRootInterpolation u (a (e j)) (hi j)).measurable) hSource s t hst.le ht
    have hp : Even (2 * m) := ⟨m, two_mul m⟩
    have ht0 : t ≠ 0 := ne_of_gt ((zero_le : 0 ≤ s).trans_lt hst)
    have hEq (x : ℝ → Configuration) :
        |finiteSourceStatistic ξ φ t x - finiteSourceStatistic ξ φ s x| ^ (2 * m) =
          (vagueTest φ (x t) - if s = 0 then vagueTest φ ξ else vagueTest φ (x s)) ^ (2 * m) := by
      rw [hp.pow_abs]
      simp only [finiteSourceStatistic, ite_eq_right ht0]
    have hI : 0 ≤ ∫ x, |finiteSourceStatistic ξ φ t x - finiteSourceStatistic ξ φ s x| ^ (2 * m) ∂P :=
      integral_nonneg (fun _ => by positivity)
    have hn := congrArg norm he
    rw [Complex.norm_real, ← integral_congr_ae (Eventually.of_forall hEq),
      Real.norm_of_nonneg hI] at hn
    exact hn.trans_le ((norm_sum_le _ _).trans hin)
  · have hq : 2 * m ≠ 0 := by omega
    simp [zero_pow hq, zero_pow hm.ne']

end InfiniteDyson
