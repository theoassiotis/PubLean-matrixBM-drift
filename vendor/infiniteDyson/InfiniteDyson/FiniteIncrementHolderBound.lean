module

public import InfiniteDyson.FiniteInterpolationMomentBounds
public import InfiniteDyson.FiniteComplexIncrementMoments
public import InfiniteDyson.FiniteBrownianSupportDecay
public import Mathlib.MeasureTheory.Function.L2Space

/-! The three Hölder factors of Assiotis–Li v1, Lemma 4.7, (4.16). -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal

namespace InfiniteDyson

private theorem integral_mul_le_sqrt_sq_mul_sqrt_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hfn : ∀ ω, 0 ≤ f ω) (hgn : ∀ ω, 0 ≤ g ω) :
    (∫ ω, f ω * g ω ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have e : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hn {f : Ω → ℝ} (h : MemLp f 2 P) : MemLp f (ENNReal.ofReal 2) P := e.symm ▸ h
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hfn) (Eventually.of_forall hgn) (hn hf) (hn hg)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

/-- Hölder with exponents 2, 4, 4, given actual integrable powers.
Both applications are to nonnegative functions on the same measure space. -/
theorem integral_mul_mul_le_holder_two_four_four
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g h : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) (hh : AEStronglyMeasurable h P)
    (hfn : ∀ ω, 0 ≤ f ω) (hgn : ∀ ω, 0 ≤ g ω) (hhn : ∀ ω, 0 ≤ h ω)
    (hfi : Integrable (fun ω => f ω ^ 2) P)
    (hgi : Integrable (fun ω => g ω ^ 4) P)
    (hhi : Integrable (fun ω => h ω ^ 4) P) :
    Integrable (fun ω => f ω * g ω * h ω) P ∧
    (∫ ω, f ω * g ω * h ω ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) *
        ((∫ ω, g ω ^ 4 ∂P) ^ (1 / 4 : ℝ)) * ((∫ ω, h ω ^ 4 ∂P) ^ (1 / 4 : ℝ)) := by
  have hG : MemLp (fun ω => g ω ^ 2) 2 P := (memLp_two_iff_integrable_sq (hg.pow 2)).mpr
    (by simpa only [Pi.pow_apply, ← pow_mul, Nat.reduceMul] using hgi)
  have hH : MemLp (fun ω => h ω ^ 2) 2 P := (memLp_two_iff_integrable_sq (hh.pow 2)).mpr
    (by simpa only [Pi.pow_apply, ← pow_mul, Nat.reduceMul] using hhi)
  have hGH₂ : Integrable (fun ω => (g ω * h ω) ^ 2) P := by
    apply (hG.integrable_mul hH).congr
    exact Eventually.of_forall fun ω => (mul_pow (g ω) (h ω) 2).symm
  have hGI := integral_mul_le_sqrt_sq_mul_sqrt_sq hG hH
    (fun ω => sq_nonneg _) (fun ω => sq_nonneg _)
  simp only [← pow_mul, Nat.reduceMul] at hGI
  have hF := (memLp_two_iff_integrable_sq hf).mpr hfi
  have hGH := (memLp_two_iff_integrable_sq (hg.mul hh)).mpr hGH₂
  refine ⟨(hF.integrable_mul hGH).congr (Eventually.of_forall fun ω =>
    (mul_assoc (f ω) (g ω) (h ω)).symm), ?_⟩
  calc
    _ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω * h ω) ^ 2 ∂P) := by
      simpa only [Pi.mul_apply, mul_assoc] using integral_mul_le_sqrt_sq_mul_sqrt_sq hF hGH hfn
        (fun ω => mul_nonneg (hgn ω) (hhn ω))
    _ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) *
        Real.sqrt (Real.sqrt (∫ ω, g ω ^ 4 ∂P) * Real.sqrt (∫ ω, h ω ^ 4 ∂P)) := by
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
      simpa only [mul_pow] using hGI
    _ = _ := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg
        (fun _ => pow_nonneg (hgn _) _)), ← Real.rpow_mul (integral_nonneg
        (fun _ => pow_nonneg (hhn _) _))]
      norm_num
      ring

/-- The bound on one term retained by the unused-column integration. Its
constant is independent of the active labels, starts and observation times.
The growth exponent is selected before the interpolation functions. -/
theorem BrownianFamily.exists_weightedInterpolationIncrement_bound
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {F : Filtration Time mΩ} {H : Filtration Time mΨ}
    {B : Particles Ω} {W : Particles Ψ} (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    (T : Time) {R : ℝ} (hR : 0 ≤ R) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧
    ∀ {n m : ℕ} (p : Fin n → ℕ), (∀ j, 0 < p j) → (∑ j, p j) = 2 * m →
    ∀ (L : ℝ≥0) (C : ℝ), 0 ≤ C → ∃ A : ℝ, 0 ≤ A ∧
    ∀ (ℓ k : Fin n → ℤ), Injective ℓ → Injective k →
    ∀ (x : Fin n → ℝ) (K : Set ℝ), MeasurableSet K → K ⊆ Icc (-R) R →
    ∀ (φ : ℝ → ℝ), LipschitzWith L φ → (∀ y ∉ K, φ y = 0) →
    ∀ (f : Fin n → ℂ → ℂ), (∀ j, Measurable (f j)) →
      (∀ j z, ‖f j z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + (x j) ^ 2))) →
    ∀ s t : Time, s ≤ t → t ≤ T →
      let G (ω : Ω) : ℝ := ∏ j, (φ (x j + B (ℓ j) t ω) - φ (x j + B (ℓ j) s ω)) ^ p j
      let D (a : Ω × Ψ) := (Matrix.of (fun i j => f i
        (((x j + B (ℓ j) T a.1 : ℝ) : ℂ) + Complex.I * (W (k j) T a.2 : ℂ)))).det
      Integrable (fun a => (G a.1 : ℂ) * D a) (P.prod Q) ∧
      ‖∫ a, (G a.1 : ℂ) * D a ∂P.prod Q‖ ≤
        A * ((t - s : Time) : ℝ) ^ m * Real.exp (-c * ∑ j, (x j) ^ 2) := by
  have : IsProbabilityMeasure P :=
    ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure Q :=
    ((hW.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨η₀, M, hη₀, hM, hdet⟩ := BrownianFamily.exists_interpolationDet_fourth_bound T
  let decay := 1 / (32 * ((T : ℝ) + 1))
  have hDecay : 0 < decay := by positivity
  let η := min η₀ (decay / 6)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  refine ⟨η, decay / 2, hη, by positivity, ?_⟩
  intro n m p hp hsum L C hC
  let U := ∏ j, (L : ℝ) ^ (2 * p j) * gaussianEvenMoment (p j)
  let V := ((2 * Real.exp (R ^ 2 / (2 * ((T : ℝ) + 1)))) ^ n) ^ (1 / 4 : ℝ)
  let Z := (n.factorial : ℝ) * (C * M) ^ n
  have hU : 0 ≤ U := Finset.prod_nonneg fun j _ =>
    mul_nonneg (by positivity) (gaussianEvenMoment_nonneg (p j))
  have hV : 0 ≤ V := by positivity [V]
  have hZ : 0 ≤ Z := by positivity [Z]
  refine ⟨Real.sqrt U * V * Z, by positivity, ?_⟩
  intro ℓ k hℓ hk x K hK hKR φ hφ hzero f hf hbound s t hst ht
  change _ ∧ _
  let δ (j : Fin n) (ω : Ω) := φ (x j + B (ℓ j) t ω) - φ (x j + B (ℓ j) s ω)
  let G (ω : Ω) := ∏ j, (δ j ω) ^ p j
  let G₀ (ω : Ω) := ∏ j, ‖δ j ω‖ ^ p j
  let I (ω : Ω) := ∏ j, brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω
  let ze (j : Fin n) (a : Ω × Ψ) : ℂ :=
    (((x j + B (ℓ j) T a.1 : ℝ) : ℂ) + Complex.I * (W (k j) T a.2 : ℂ))
  let D (a : Ω × Ψ) := (Matrix.of (fun i j => f i (ze j a))).det
  have hδ (j : Fin n) : Measurable (δ j) := by
    dsimp [δ]
    have hbt : Measurable (B (ℓ j) t) := (hB.stronglyAdapted (ℓ j) t).measurable.mono (F.le _) le_rfl
    have hbs : Measurable (B (ℓ j) s) := (hB.stronglyAdapted (ℓ j) s).measurable.mono (F.le _) le_rfl
    exact (hφ.continuous.measurable.comp (measurable_const.add hbt)).sub
      (hφ.continuous.measurable.comp (measurable_const.add hbs))
  have hG₀ : Measurable G₀ := Finset.measurable_prod _ (fun j _ => (hδ j).norm.pow_const _)
  have hG : Measurable G := Finset.measurable_prod _ (fun j _ => (hδ j).pow_const _)
  have hD : Measurable D := measurable_interpolationDet f hf ze (fun j => by
    dsimp [ze]
    have hbm : Measurable (B (ℓ j) T) := (hB.stronglyAdapted (ℓ j) T).measurable.mono (F.le _) le_rfl
    have hwm : Measurable (W (k j) T) := (hW.stronglyAdapted (k j) T).measurable.mono (H.le _) le_rfl
    fun_prop)
  have hI : Measurable I := by
    apply Finset.measurable_prod
    intro j _
    exact measurable_const.indicator (hB.measurableSet_endpointHit (ℓ j) hK (x j) s t)
  have hG₀n (ω : Ω) : 0 ≤ G₀ ω := Finset.prod_nonneg fun _ _ => by positivity
  have hIn (ω : Ω) : 0 ≤ I ω := Finset.prod_nonneg fun j _ =>
    brownianEndpointHitIndicator_nonneg K (x j) (B (ℓ j)) s t ω
  have hI4 (ω : Ω) : I ω ^ 4 = I ω := by
    dsimp only [I]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j _
    unfold brownianEndpointHitIndicator Set.indicator
    split_ifs <;> norm_num
  have hmask (ω : Ω) : ‖G ω‖ = G₀ ω * I ω := by
    dsimp only [G, G₀, I]
    rw [norm_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [norm_pow]
    by_cases he : ω ∈ brownianEndpointHit K (x j) (B (ℓ j)) s t
    · simp [brownianEndpointHitIndicator, he]
    · have hno : x j + B (ℓ j) s ω ∉ K ∧ x j + B (ℓ j) t ω ∉ K := by
        simpa only [brownianEndpointHit, Set.mem_ofPred_eq, not_or] using he
      have hz : δ j ω = 0 := by simp only [δ, hzero _ hno.1, hzero _ hno.2, sub_self]
      simp [hz, (hp j).ne']
  have hG₂ : (fun ω => G₀ ω ^ 2) = (fun ω => ∏ j, ‖δ j ω‖ ^ (2 * p j)) := by
    funext ω
    dsimp only [G₀]
    rw [← Finset.prod_pow]
    simp only [← pow_mul, Nat.mul_comm 2]
  have hinc := hB.integral_lipschitz_increment_prod_le ℓ hℓ hst p x (fun _ => L)
    (fun _ => φ) (fun _ => hφ)
  have hIncInt : Integrable (fun ω => G₀ ω ^ 2) P := hG₂.symm ▸ hinc.1
  have hfSup := measurePreserving_fst (μ := P) (ν := Q)
  have hIncBound : Real.sqrt (∫ a : Ω × Ψ, G₀ a.1 ^ 2 ∂P.prod Q) ≤
      Real.sqrt U * ((t - s : Time) : ℝ) ^ m := by
    change Real.sqrt (∫ a : Ω × Ψ, ((fun ω => G₀ ω ^ 2) ∘ Prod.fst) a ∂P.prod Q) ≤ _
    rw [hfSup.hasLaw.integral_comp hIncInt.aestronglyMeasurable, hG₂]
    apply (Real.sqrt_le_sqrt hinc.2).trans_eq
    change Real.sqrt (U * ((t - s : Time) : ℝ) ^ (∑ j, p j)) = _
    rw [hsum, Nat.mul_comm 2, pow_mul, Real.sqrt_mul hU, Real.sqrt_sq (by positivity)]
  have hIInt : Integrable I P := hB.integrable_prod_endpointHitIndicator ℓ hK x s t
  have hI₂ : (∫ a : Ω × Ψ, I a.1 ^ 4 ∂P.prod Q) ^ (1 / 4 : ℝ) ≤
      V * Real.exp (-decay * ∑ j, (x j) ^ 2) := by
    simp_rw [hI4]
    change (∫ a : Ω × Ψ, (I ∘ Prod.fst) a ∂P.prod Q) ^ (1 / 4 : ℝ) ≤ _
    rw [hfSup.hasLaw.integral_comp hIInt.aestronglyMeasurable]
    have he := hB.rpow_integral_prod_endpointHitIndicator_le ℓ hℓ hK hR hKR x (hst.trans ht) ht
    convert he using 3
    dsimp only [decay]
    ring
  have hDet := hdet hB hW ℓ k hℓ hk x f hf C η hC hη.le (min_le_left _ _) hbound
  simp only [Fintype.card_fin] at hDet
  have hDetInt : Integrable (fun a => ‖D a‖ ^ 4) (P.prod Q) := hDet.1
  have hDet₂ : (∫ a, ‖D a‖ ^ 4 ∂P.prod Q) ^ (1 / 4 : ℝ) ≤
      Z * Real.exp (3 * η * ∑ j, (x j) ^ 2) := by
    apply (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hDet.2
      (by norm_num : 0 ≤ (1 / 4 : ℝ))).trans_eq
    change (Z ^ 4 * Real.exp (12 * η * ∑ j, (x j) ^ 2)) ^ (1 / 4 : ℝ) = _
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
      ← Real.rpow_natCast_mul hZ]
    rw [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [show (12 * η * ∑ j, (x j) ^ 2) * (1 / 4 : ℝ) = 3 * η * ∑ j, (x j) ^ 2 by ring]
  have hh := integral_mul_mul_le_holder_two_four_four
    (hG₀.comp measurable_fst).aestronglyMeasurable (hI.comp measurable_fst).aestronglyMeasurable
    hD.norm.aestronglyMeasurable (fun a => hG₀n a.1) (fun a => hIn a.1) (fun _ => norm_nonneg _)
    (hfSup.integrable_comp_of_integrable hIncInt)
    (hfSup.integrable_comp_of_integrable (hIInt.congr (Eventually.of_forall fun ω => (hI4 ω).symm)))
    hDetInt
  have he (a : Ω × Ψ) : ‖(G a.1 : ℂ) * D a‖ = G₀ a.1 * I a.1 * ‖D a‖ := by
    rw [norm_mul, Complex.norm_real, hmask]
  have hIntegrable := hh.1.mono' (hG.complex_ofReal.comp measurable_fst |>.mul hD).aestronglyMeasurable
    (Eventually.of_forall fun a => (he a).le)
  refine ⟨hIntegrable, ?_⟩
  change ‖∫ a, (G a.1 : ℂ) * D a ∂P.prod Q‖ ≤ _
  calc
    _ ≤ ∫ a, ‖(G a.1 : ℂ) * D a‖ ∂P.prod Q := norm_integral_le_integral_norm _
    _ ≤ _ := by
      simp_rw [he]
      exact hh.2
    _ ≤ (Real.sqrt U * ((t - s : Time) : ℝ) ^ m) *
        (V * Real.exp (-decay * ∑ j, (x j) ^ 2)) * (Z * Real.exp (3 * η * ∑ j, (x j) ^ 2)) := by
      gcongr <;> first | exact hIncBound | exact hI₂
    _ = (Real.sqrt U * V * Z) * ((t - s : Time) : ℝ) ^ m *
        Real.exp ((-decay + 3 * η) * ∑ j, (x j) ^ 2) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := by
      gcongr
      have hsmall : η ≤ decay / 6 := min_le_right _ _
      linarith

end InfiniteDyson
