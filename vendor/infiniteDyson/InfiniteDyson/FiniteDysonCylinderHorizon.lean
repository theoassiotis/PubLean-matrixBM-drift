module

public import InfiniteDyson.FiniteDysonComplexRepresentation

/-! Arbitrary terminal horizons for the finite complex Brownian cylinder
representation in Assiotis–Li v1, Theorem 4.5. A terminal row is appended
only when the observation grid does not already end at the chosen horizon.
The source interpolation weight is a separate adapter. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace InfiniteDyson

private theorem strictMono_snoc_horizon {m : ℕ} {t : Fin m → Time}
    (ht : StrictMono t) {T : Time} (hT : ∀ k, t k < T) :
    StrictMono (Fin.snoc t T) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hT i
    | cast j =>
      simpa only [Fin.snoc_castSucc] using ht (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- The terminal determinant may be evaluated at any positive horizon
containing the chronological positive observation grid. The observable
does not have to depend on the horizon, and the observation grid may be empty.
The common drift in the Dyson coordinates is exactly `-c`. -/
theorem HasGaussianDysonTransitions.integral_grid_eq_complex_brownian_at_horizon
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T) (c : ℝ)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ σ y, G (finiteRowCoordinatePerm σ y) = G y) :
    let Z (ω : Ω') (k : Fin m) (i : Fin n) := x.val i + B (ℓ i) (t k) ω
    let b (ω : Ω') (i : Fin n) := x.val i + B (ℓ i) T ω
    let w (ω : Ψ) (i : Fin n) := W (ι i) T ω
    (↑(∫ ω, G (fun k i => (Y (t k) ω).val i - c * (t k : ℝ)) ∂P) : ℂ) =
      ∫ p : Ω' × Ψ, (G (Z p.1) : ℂ) *
        (finiteComplexGaussianDriftWeight x.val c (b p.1) (w p.2) *
          finiteComplexLagrangeDeterminant (fun i => (x.val i : ℂ))
            (fun i => (b p.1 i : ℂ)) (w p.2)) ∂Q.prod R := by
  by_cases hlast : finiteGridLast 0 m t = T
  · simpa only [hlast] using hK.integral_grid_eq_complex_brownian
      hY hB hW x h0 ℓ ι hℓ hι t ht hpos c G hG C hC hsym
  have hlt : ∀ k, t k < T := by
    intro k
    cases m with
    | zero => exact Fin.elim0 k
    | succ m =>
      have hne : t (Fin.last m) ≠ T := hlast
      exact (ht.monotone (Fin.le_last k)).trans_lt (lt_of_le_of_ne (hle _) hne)
  let t' : Fin (m + 1) → Time := Fin.snoc t T
  let G' : (Fin (m + 1) → Fin n → ℝ) → ℝ := fun y => G (fun k => y k.castSucc)
  have ht' : StrictMono t' := strictMono_snoc_horizon ht hlt
  have hpos' : ∀ k, 0 < t' k := by
    intro k
    induction k using Fin.lastCases with
    | last => simpa only [t', Fin.snoc_last] using hT
    | cast k => simpa only [t', Fin.snoc_castSucc] using hpos k
  have hG' : Measurable G' := hG.comp (Measurable.of_eval fun k => measurable_pi_apply k.castSucc)
  have hsym' : ∀ σ y, G' (finiteRowCoordinatePerm σ y) = G' y := by
    intro σ y
    exact hsym (fun k => σ k.castSucc) (fun k => y k.castSucc)
  have he := hK.integral_grid_eq_complex_brownian hY hB hW x h0 ℓ ι hℓ hι
    t' ht' hpos' c G' hG' C (fun y => hC _) hsym'
  simpa only [G', t', finiteGridLast, Fin.snoc_castSucc, Fin.snoc_last] using he

/-- A cylinder may also include its deterministic initial row. Only the
positive-time rows are permuted; the initial row is the prescribed `x`.
Thus a time-zero observation can be retained without putting zero into
the strictly positive grid. -/
theorem HasGaussianDysonTransitions.integral_grid_with_initial_eq_complex_brownian_at_horizon
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (T : Time) (hT : 0 < T) (hle : ∀ k, t k ≤ T) (c : ℝ)
    (G : (Fin (m + 1) → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ σ y,
      G (Fin.cons x.val (finiteRowCoordinatePerm σ y)) = G (Fin.cons x.val y)) :
    let Z (ω : Ω') (k : Fin m) (i : Fin n) := x.val i + B (ℓ i) (t k) ω
    let b (ω : Ω') (i : Fin n) := x.val i + B (ℓ i) T ω
    let w (ω : Ψ) (i : Fin n) := W (ι i) T ω
    (↑(∫ ω, G (Fin.cons x.val
      (fun k i => (Y (t k) ω).val i - c * (t k : ℝ))) ∂P) : ℂ) =
      ∫ p : Ω' × Ψ, (G (Fin.cons x.val (Z p.1)) : ℂ) *
        (finiteComplexGaussianDriftWeight x.val c (b p.1) (w p.2) *
          finiteComplexLagrangeDeterminant (fun i => (x.val i : ℂ))
            (fun i => (b p.1 i : ℂ)) (w p.2)) ∂Q.prod R := by
  have hcons : Measurable (fun y : Fin m → Fin n → ℝ =>
      (Fin.cons x.val y : Fin (m + 1) → Fin n → ℝ)) := by
    apply Measurable.of_eval
    intro k
    refine Fin.cases measurable_const (fun j => ?_) k
    exact measurable_pi_apply j
  exact hK.integral_grid_eq_complex_brownian_at_horizon hY hB hW x h0 ℓ ι hℓ hι
    t ht hpos T hT hle c (fun y => G (Fin.cons x.val y)) (hG.comp hcons)
    C (fun y => hC _) hsym

end InfiniteDyson
