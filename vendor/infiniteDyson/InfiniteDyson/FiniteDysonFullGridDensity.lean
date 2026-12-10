module

public import InfiniteDyson.FiniteDysonBrownianRepresentation

/-! The finite Dyson chronological density on the full product of labelled
rows. Passing from the strict row chamber contributes one `n!` for each
observation time. The density is used only with separately symmetric tests
when identifying the ordered Dyson law. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal ProbabilityTheory BigOperators Classical

namespace InfiniteDyson

/-- The killed chain is the full independent-row permutation sum of the
scalar chain, with no normalization factor. -/
theorem finiteKilledChainWeight_eq_sum_rowPerm {m n : ℕ}
    (p : Fin m → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) :
    finiteKilledChainWeight p x y =
      ∑ σ : Fin m → Equiv.Perm (Fin n),
        finiteScalarChainWeight p x (finiteRowCoordinatePerm σ y) := by
  simpa only [Equiv.coe_refl, Function.comp_id, Equiv.Perm.sign_refl,
    Int.cast_one, Units.val_one, one_mul] using
    (sum_finiteScalarChainWeight_permutations p x y (Equiv.refl _)).symm

/-- Independent permutations at every observation time leave the actual
killed chain invariant; all intermediate and terminal signs cancel. -/
theorem finiteKilledChainWeight_rowPermInvariant {m n : ℕ}
    (p : Fin m → ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (τ : Fin m → Equiv.Perm (Fin n)) (y : Fin m → Fin n → ℝ) :
    finiteKilledChainWeight p x (finiteRowCoordinatePerm τ y) = finiteKilledChainWeight p x y := by
  rw [finiteKilledChainWeight_eq_sum_rowPerm, finiteKilledChainWeight_eq_sum_rowPerm]
  let e := Equiv.piCongrRight (fun k : Fin m => Equiv.mulLeft (τ k))
  convert! Equiv.sum_comp e (fun σ : Fin m → Equiv.Perm (Fin n) =>
    finiteScalarChainWeight p x (finiteRowCoordinatePerm σ y)) using 1

/-- Full-space integrability follows by summing the finitely many
measure-preserving permutations of the integrable Gaussian scalar chain. -/
theorem integrable_finiteGaussianKilledChainWeight {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → Time) (hv : ∀ k, v k ≠ 0) :
    Integrable (finiteKilledChainWeight (fun k a b => gaussianPDFReal a (v k) b) x) := by
  have hs : Integrable (finiteScalarChainWeight (fun k a b => gaussianPDFReal a (v k) b) x) := by
    simpa only [mul_one] using integrable_finiteGaussianScalarChainWeight_bounded x v hv
      (fun _ => 1) measurable_const 1 (by intro y; norm_num)
  have hi (σ : Fin m → Equiv.Perm (Fin n)) :=
    (measurePreserving_finiteRowCoordinatePerm σ).integrable_comp_of_integrable hs
  apply (integrable_finsetSum Finset.univ (fun σ _ => hi σ)).congr
  exact Eventually.of_forall fun y =>
    (finiteKilledChainWeight_eq_sum_rowPerm _ x y).symm

/-- The normalized full labelled-row density. For a strictly ordered initial
tuple the empty grid has density one, and each observation contributes one factorial. -/
def finiteGaussianFullGridDensity {m n : ℕ} (x : Fin n → ℝ)
    (v : Fin m → Time) (y : Fin m → Fin n → ℝ) : ℝ :=
  finiteKilledChainWeight (fun k a b => gaussianPDFReal a (v k) b) x y /
    (vandermonde x * (n.factorial : ℝ) ^ m)

theorem measurable_finiteGaussianFullGridDensity {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → Time) : Measurable (finiteGaussianFullGridDensity x v) := by
  exact (measurable_finiteKilledChainWeight (fun k a b => gaussianPDFReal a (v k) b) x (fun k =>
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).div_const _

theorem integrable_finiteGaussianFullGridDensity {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → Time) (hv : ∀ k, v k ≠ 0) :
    Integrable (finiteGaussianFullGridDensity x v) :=
  (integrable_finiteGaussianKilledChainWeight x v hv).div_const _

/-- Bounded measurable tests have a genuine full-space integral, even
without symmetry. Symmetry is needed only for identification with the ordered law. -/
theorem integrable_finiteGaussianFullGridDensity_bounded {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → Time) (hv : ∀ k, v k ≠ 0)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun y => G y * finiteGaussianFullGridDensity x v y) := by
  simpa only [mul_comm] using (integrable_finiteGaussianFullGridDensity x v hv).bdd_mul
    hG.aestronglyMeasurable (Eventually.of_forall hC)

private theorem card_finiteRowPerm_real (m n : ℕ) :
    (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) ^ m := by
  simp [Fintype.card_perm]

/-- The normalized full-space integral is exactly the chamber integral.
Its factorial is the number of independent row permutations, not a
normalization borrowed from a single-time density. -/
theorem integral_finiteGaussianFullGridDensity_eq_chamber {m n : ℕ}
    (x : StrictY n) (v : Fin m → Time) (hv : ∀ k, v k ≠ 0)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ σ y, G (finiteRowCoordinatePerm σ y) = G y) :
    (∫ y, G y * finiteGaussianFullGridDensity x.val v y) =
      ∫ y in finiteRowStrictChamber m n,
        G y * finiteKilledChainWeight (fun k a b => gaussianPDFReal a (v k) b) x.val y /
          vandermonde x.val := by
  rw [integral_eq_integral_finiteRowStrictChamber_sum_permutations _
    (integrable_finiteGaussianFullGridDensity_bounded x.val v hv G hG C hC)]
  apply setIntegral_congr_fun (measurableSet_finiteRowStrictChamber m n)
  intro y _
  simp_rw [hsym, finiteGaussianFullGridDensity, finiteKilledChainWeight_rowPermInvariant]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_finiteRowPerm_real]
  have hfact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hfact, (vandermonde_pos x.property).ne']

/-- The actual ordered Dyson grid law, tested by any bounded Borel
observable symmetric independently at every observation time, has the
full labelled-row density with denominator `vandermonde x * (n!)^m`. -/
theorem HasGaussianDysonTransitions.integral_grid_eq_full_density
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ σ y, G (finiteRowCoordinatePerm σ y) = G y) :
    (∫ ω, G (fun k => (Y (t k) ω).val) ∂P) =
      ∫ y : Fin m → Fin n → ℝ,
        G y * finiteKilledChainWeight (fun k a b => gaussianPDFReal a (finiteGridElapsed t k) b)
          x.val y / (vandermonde x.val * (n.factorial : ℝ) ^ m) := by
  have hfull := integral_finiteGaussianFullGridDensity_eq_chamber x (finiteGridElapsed t)
    (finiteGridElapsed_ne_zero ht hpos) G hG C hC hsym
  have hchamber := hK.integral_grid_eq_killed hY x h0 t ht hpos G hG
  exact hchamber.trans (by simpa only [finiteGaussianFullGridDensity, mul_div_assoc] using hfull.symm)

/-- A direct consumer for the actual finite `β = 2` SDE in its supplied
Brownian filtration, with its active integer labels ordered by `e`.
No transition-law premise remains in this statement. -/
theorem FiniteDysonSolution.integral_grid_eq_full_density
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution P F B 2 I x X) (hB : BrownianFamily P F B)
    (e : Fin n ≃o I) (hx : StrictMono (fun i => x (e i)))
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ σ y, G (finiteRowCoordinatePerm σ y) = G y) :
    (∫ ω, G (fun k i => X (e i) (t k) ω) ∂P) =
      ∫ y : Fin m → Fin n → ℝ,
        G y * finiteKilledChainWeight (fun k a b => gaussianPDFReal a (finiteGridElapsed t k) b)
          (fun i => x (e i)) y /
            (vandermonde (fun i => x (e i)) * (n.factorial : ℝ) ^ m) := by
  let x₀ : StrictY n := ⟨fun i => x (e i), hx⟩
  have hstate : strictDysonState (fun i => x (e i)) = x₀ :=
    Subtype.ext (strictDysonState_val hx)
  have h0 : ∀ᵐ ω ∂P, finiteChamberProcess X e 0 ω = x₀ :=
    (hX.ae_finiteChamberProcess_initial hB e).mono fun ω hω => hω.trans hstate
  have hfull := (hX.hasGaussianDysonTransitions hB e).integral_grid_eq_full_density
    (hX.adapted_finiteChamberProcess e) x₀ h0 t ht hpos G hG C hC hsym
  refine Eq.trans ?_ hfull
  apply integral_congr_ae
  filter_upwards [hX.ae_finiteChamberProcess_val e] with ω hω
  apply congrArg G
  funext k
  exact (hω (t k)).symm

/-- Normalization of the full density follows from the actual chronological
probability law, with the same factorial for every integrated row. -/
theorem HasGaussianDysonTransitions.integral_full_density_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k) :
    (∫ y : Fin m → Fin n → ℝ, finiteGaussianFullGridDensity x.val (finiteGridElapsed t) y) = 1 := by
  have h := hK.integral_grid_eq_full_density hY x h0 t ht hpos
    (fun _ => 1) measurable_const 1 (by intro y; norm_num) (by intro σ y; rfl)
  simpa only [finiteGaussianFullGridDensity, one_mul, integral_const, probReal_univ,
    smul_eq_mul] using h.symm

@[simp] theorem finiteGaussianFullGridDensity_empty {n : ℕ} (x : StrictY n)
    (v : Fin 0 → Time) (y : Fin 0 → Fin n → ℝ) :
    finiteGaussianFullGridDensity x.val v y = 1 := by
  simp [finiteGaussianFullGridDensity, finiteKilledChainWeight, finiteRowKernelChainWeight,
    (vandermonde_pos x.property).ne']

private theorem finiteGaussianKilledChainWeight_nonneg_on_chamber {m n : ℕ}
    (v : Fin m → Time) (x : Fin n → ℝ) (hx : Monotone x)
    (y : Fin m → Fin n → ℝ) (hy : ∀ k, Monotone (y k)) :
    0 ≤ finiteKilledChainWeight (fun k a b => gaussianPDFReal a (v k) b) x y := by
  induction m generalizing x with
  | zero => exact vandermonde_nonneg hx
  | succ m ih =>
    change 0 ≤ determinantKernel (fun a b => gaussianPDFReal a (v 0) b) x (y 0) *
      finiteKilledChainWeight (fun k a b => gaussianPDFReal a (Fin.tail v k) b) (y 0) (Fin.tail y)
    exact mul_nonneg (gaussian_determinant_nonneg x (y 0) (v 0) hx (hy 0))
      (ih (Fin.tail v) (y 0) (hy 0) (Fin.tail y) (fun k => hy k.succ))

/-- Sorting each row and using permutation invariance proves pointwise
nonnegativity of the full Gaussian killed chain, including collision rows. -/
theorem finiteGaussianKilledChainWeight_nonneg {m n : ℕ}
    (v : Fin m → Time) (x : Fin n → ℝ) (hx : Monotone x)
    (y : Fin m → Fin n → ℝ) :
    0 ≤ finiteKilledChainWeight (fun k a b => gaussianPDFReal a (v k) b) x y := by
  let σ : Fin m → Equiv.Perm (Fin n) := fun k => Tuple.sort (y k)
  have hs := finiteGaussianKilledChainWeight_nonneg_on_chamber v x hx
    (finiteRowCoordinatePerm σ y) (fun k => Tuple.monotone_sort (y k))
  rwa [finiteKilledChainWeight_rowPermInvariant] at hs

/-- In particular the full density for a strictly ordered starting tuple
is pointwise nonnegative, which is stronger than almost-everywhere nonnegativity. -/
theorem finiteGaussianFullGridDensity_nonneg {m n : ℕ}
    (x : StrictY n) (v : Fin m → Time) (y : Fin m → Fin n → ℝ) :
    0 ≤ finiteGaussianFullGridDensity x.val v y := by
  exact div_nonneg (finiteGaussianKilledChainWeight_nonneg v x.val x.property.monotone y)
    (mul_nonneg (vandermonde_pos x.property).le (by positivity))

theorem ae_finiteGaussianFullGridDensity_nonneg {m n : ℕ}
    (x : StrictY n) (v : Fin m → Time) :
    ∀ᵐ y : Fin m → Fin n → ℝ, 0 ≤ finiteGaussianFullGridDensity x.val v y :=
  Eventually.of_forall (finiteGaussianFullGridDensity_nonneg x v)

/-- A collision at any observation row makes its incoming determinant
zero, so the entire killed chain vanishes pointwise. -/
theorem finiteKilledChainWeight_eq_zero_of_row_collision {m n : ℕ}
    (p : Fin m → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ)
    (k : Fin m) (i j : Fin n) (hne : i ≠ j) (hcollision : y k i = y k j) :
    finiteKilledChainWeight p x y = 0 := by
  have hd : determinantKernel (p k) (finiteChronologicalPreviousRow x y k) (y k) = 0 := by
    apply Matrix.det_zero_of_column_eq hne
    intro r
    change p k (finiteChronologicalPreviousRow x y k r) (y k i) =
      p k (finiteChronologicalPreviousRow x y k r) (y k j)
    rw [hcollision]
  rw [finiteKilledChainWeight_eq_prod, Finset.prod_eq_zero (Finset.mem_univ k) hd, zero_mul]

theorem finiteGaussianFullGridDensity_eq_zero_of_row_collision {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → Time) (y : Fin m → Fin n → ℝ)
    (k : Fin m) (i j : Fin n) (hne : i ≠ j) (hcollision : y k i = y k j) :
    finiteGaussianFullGridDensity x v y = 0 := by
  rw [finiteGaussianFullGridDensity,
    finiteKilledChainWeight_eq_zero_of_row_collision _ x y k i j hne hcollision, zero_div]

end InfiniteDyson
