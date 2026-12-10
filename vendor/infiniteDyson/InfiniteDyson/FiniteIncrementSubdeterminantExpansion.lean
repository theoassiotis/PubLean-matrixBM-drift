module

public import InfiniteDyson.FiniteComplexBrownianSubdeterminant
public import InfiniteDyson.FiniteDysonSourceConstruction

/-! Tuple-indexed increment expansion for Lemma 4.7 and Corollary 4.6.
The image of each tuple supplies its distinct selected particle labels, and
its fibre cardinalities are the positive exponents summing to the power. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Topology Classical CompactlySupported
namespace InfiniteDyson

/-- The distinct labels used by a tuple in the power expansion. -/
def finiteIncrementSelectedSet {q n : ℕ} (f : Fin q → Fin n) : Finset (Fin n) :=
  Finset.univ.image f

/-- The multiplicity of one label in the tuple. -/
def finiteIncrementMultiplicity {q n : ℕ} (f : Fin q → Fin n) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun k => f k = j)).card

/-- At most q distinct particle positions occur in a q-tuple. -/
theorem finiteIncrementSelectedSet_card_le {q n : ℕ} (f : Fin q → Fin n) :
    (finiteIncrementSelectedSet f).card ≤ q := by
  exact (Finset.card_image_le).trans_eq (by simp)

@[simp] theorem finiteIncrementSelectedSet_zero {n : ℕ} (f : Fin 0 → Fin n) :
    finiteIncrementSelectedSet f = ∅ := by
  simp [finiteIncrementSelectedSet]

/-- The tuple as a map into its actual selected set. -/
def finiteIncrementSelection {q n : ℕ} (f : Fin q → Fin n) (k : Fin q) :
    {j : Fin n // j ∈ finiteIncrementSelectedSet f} :=
  ⟨f k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩

/-- The product increment attached to one tuple, seeing only its selected paths. -/
def finiteIncrementTupleWeight {q n : ℕ} (φ : ℝ → ℂ) (s t : Time)
    (f : Fin q → Fin n)
    (y : {j : Fin n // j ∈ finiteIncrementSelectedSet f} → Time → ℝ) : ℂ :=
  ∏ k, (φ (y (finiteIncrementSelection f k) t) - φ (y (finiteIncrementSelection f k) s))

/-- The linear statistic increment of a finite real path vector. -/
def finiteLinearStatisticIncrement {n : ℕ} (φ : ℝ → ℂ) (s t : Time)
    (y : Fin n → Time → ℝ) : ℂ := ∑ j, (φ (y j t) - φ (y j s))

theorem measurable_finiteIncrementTupleWeight {q n : ℕ} (φ : ℝ → ℂ)
    (hφ : Measurable φ) (s t : Time) (f : Fin q → Fin n) :
    Measurable (finiteIncrementTupleWeight φ s t f) := by
  apply Finset.measurable_prod
  intro k _
  exact (hφ.comp ((measurable_pi_apply t).comp
    (measurable_pi_apply (finiteIncrementSelection f k)))).sub
    (hφ.comp ((measurable_pi_apply s).comp
      (measurable_pi_apply (finiteIncrementSelection f k))))

theorem norm_finiteIncrementTupleWeight_le {q n : ℕ} (φ : ℝ → ℂ)
    {M : ℝ} (_hM : 0 ≤ M) (hφ : ∀ z, ‖φ z‖ ≤ M) (s t : Time)
    (f : Fin q → Fin n) (y) :
    ‖finiteIncrementTupleWeight φ s t f y‖ ≤ (2 * M) ^ q := by
  rw [finiteIncrementTupleWeight, norm_prod]
  calc
    _ ≤ ∏ _ : Fin q, (2 * M) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro k _
      have ht := hφ (y (finiteIncrementSelection f k) t)
      have hs := hφ (y (finiteIncrementSelection f k) s)
      exact (norm_sub_le _ _).trans (by linarith)
    _ = _ := by simp

theorem finiteLinearStatisticIncrement_pow {q n : ℕ} (φ : ℝ → ℂ) (s t : Time)
    (y : Fin n → Time → ℝ) :
    finiteLinearStatisticIncrement φ s t y ^ q =
      ∑ f : Fin q → Fin n, finiteIncrementTupleWeight φ s t f (fun j => y j) := by
  exact Fintype.sum_pow (fun j => φ (y j t) - φ (y j s)) q

/-- Every retained exponent is positive. -/
theorem finiteIncrementMultiplicity_pos {q n : ℕ} (f : Fin q → Fin n)
    (j : {j : Fin n // j ∈ finiteIncrementSelectedSet f}) :
    0 < finiteIncrementMultiplicity f j := by
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp j.property
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩

/-- The exponents sum to the original power, with the empty power included. -/
theorem sum_finiteIncrementMultiplicity {q n : ℕ} (f : Fin q → Fin n) :
    ∑ j ∈ finiteIncrementSelectedSet f, finiteIncrementMultiplicity f j = q := by
  simpa only [finiteIncrementMultiplicity, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := finiteIncrementSelectedSet f)
      (f := f) (fun k _ => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)).symm

/-- Grouping the tuple product by its image gives the source's distinct
selected positions and their positive fibre exponents. -/
theorem finiteIncrementTupleWeight_eq_prod_pow {q n : ℕ} (φ : ℝ → ℂ) (s t : Time)
    (f : Fin q → Fin n) (y : Fin n → Time → ℝ) :
    finiteIncrementTupleWeight φ s t f (fun j => y j) =
      ∏ j ∈ finiteIncrementSelectedSet f,
        (φ (y j t) - φ (y j s)) ^ finiteIncrementMultiplicity f j := by
  symm
  simpa only [finiteIncrementTupleWeight, finiteIncrementMultiplicity, Finset.prod_const,
    finiteIncrementSelection] using
    (Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := finiteIncrementSelectedSet f)
      (g := f) (fun k _ => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      (fun j => φ (y j t) - φ (y j s)))

/-- The exact reduced expansion on actual independent Brownian carriers.
Both increment times may be zero; no chronological or positive-time premise
is required for this algebraic integration step. -/
theorem BrownianFamily.integral_increment_pow_det_eq_sum_subdeterminants
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {F : Filtration Time mΩ} {H : Filtration Time mΨ}
    {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    {n : ℕ} (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    {x : Fin n → ℝ} (hx : Injective x) (s t T : Time) (c : ℝ)
    (φ : ℝ → ℂ) (hφ : Measurable φ) (M : ℝ) (hM : 0 ≤ M) (hφM : ∀ z, ‖φ z‖ ≤ M)
    (q : ℕ) :
    (∫ p : Ω × Ψ,
      finiteLinearStatisticIncrement φ s t (fun j u => x j + B (ℓ j) u p.1) ^ q *
        (Matrix.of (fun i j : Fin n => finiteDriftInterpolation x c i
          (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂P.prod Q) =
      ∑ f : Fin q → Fin n, ∫ p : Ω × Ψ,
        finiteIncrementTupleWeight φ s t f (fun j u => x j + B (ℓ j) u p.1) *
          (Matrix.of (fun i j : {j : Fin n // j ∈ finiteIncrementSelectedSet f} =>
            finiteDriftInterpolation x c i
              (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂P.prod Q := by
  have hm (f : Fin q → Fin n) : Measurable (fun y : Fin n → Time → ℝ =>
      finiteIncrementTupleWeight φ s t f (fun j => y j)) :=
    (measurable_finiteIncrementTupleWeight φ hφ s t f).comp
      (Measurable.of_eval fun j => measurable_pi_apply (j : Fin n))
  have hi (f : Fin q → Fin n) := hB.integrable_finiteDriftInterpolation_det hW ℓ κ hℓ hκ
    x id T c (fun y => finiteIncrementTupleWeight φ s t f (fun j => y j)) (hm f)
    ((2 * M) ^ q) (fun y => norm_finiteIncrementTupleWeight_le φ hM hφM s t f _)
  simp only [id_eq] at hi
  simp_rw [finiteLinearStatisticIncrement_pow, Finset.sum_mul]
  rw [integral_finsetSum _ (fun f _ => hi f)]
  apply Finset.sum_congr rfl
  intro f _
  exact hB.integral_finiteDriftInterpolation_subdeterminant hW ℓ κ hℓ hκ hx T c
    (finiteIncrementSelectedSet f) (finiteIncrementTupleWeight φ s t f)
    (measurable_finiteIncrementTupleWeight φ hφ s t f) ((2 * M) ^ q)
    (fun y => norm_finiteIncrementTupleWeight_le φ hM hφM s t f y)

/-- The same expansion with Definition 4.3's literal full source factors,
for every prescribed reciprocal embedding of the finite natural data. -/
theorem BrownianFamily.integral_source_increment_pow_det_eq_sum_subdeterminants
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {F : Filtration Time mΩ} {H : Filtration Time mΨ}
    {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    {n : ℕ} (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    {x : Fin n → ℝ} (hx : Injective x) (s t T : Time)
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = ∑ j, Measure.dirac (x j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {x i})
    (φ : ℝ → ℂ) (hφ : Measurable φ) (M : ℝ) (hM : 0 ≤ M) (hφM : ∀ z, ‖φ z‖ ≤ M)
    (q : ℕ) :
    (∫ p : Ω × Ψ,
      finiteLinearStatisticIncrement φ s t (fun j u => x j + B (ℓ j) u p.1) ^ q *
        (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (x i) (hi i)
          (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂P.prod Q) =
      ∑ f : Fin q → Fin n, ∫ p : Ω × Ψ,
        finiteIncrementTupleWeight φ s t f (fun j u => x j + B (ℓ j) u p.1) *
          (Matrix.of (fun i j : {j : Fin n // j ∈ finiteIncrementSelectedSet f} =>
            sourceRootInterpolation u (x i) (hi i)
              (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂P.prod Q := by
  simp_rw [sourceRootInterpolation_eq_finiteLagrange_of_naturalData v η hNat x hmass u r hu]
  simpa only [finiteDriftInterpolation] using
    hB.integral_increment_pow_det_eq_sum_subdeterminants hW ℓ κ hℓ hκ hx s t T
      (r - v.gamma1) φ hφ M hM hφM q

/-- Source-facing Corollary 4.6 for an arbitrary bounded Borel observable of
the selected whole real paths. The terminal time may be zero. -/
theorem BrownianFamily.integral_source_subdeterminant
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ}
    {F : Filtration Time mΩ} {H : Filtration Time mΨ} {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    {n : ℕ} (ℓ κ : Fin n → ℤ) (hℓ : Function.Injective ℓ) (hκ : Function.Injective κ)
    {x : Fin n → ℝ} (hx : Function.Injective x) (T : Time)
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = ∑ j, Measure.dirac (x j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {x i})
    (S : Finset (Fin n))
    (G : ({j : Fin n // j ∈ S} → Time → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ a, ‖G a‖ ≤ C) :
    (∫ p : Ω × Ψ,
      G (fun j t => x j + B (ℓ j) t p.1) *
        (Matrix.of (fun i j : Fin n => sourceRootInterpolation u (x i) (hi i)
          (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂P.prod Q) =
    ∫ p : Ω × Ψ,
      G (fun j t => x j + B (ℓ j) t p.1) *
        (Matrix.of (fun i j : {j : Fin n // j ∈ S} => sourceRootInterpolation u (x i) (hi i)
          (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂P.prod Q := by
  simp_rw [sourceRootInterpolation_eq_finiteLagrange_of_naturalData v η hNat x hmass u r hu]
  simpa only [finiteDriftInterpolation] using
    hB.integral_finiteDriftInterpolation_subdeterminant hW ℓ κ hℓ hκ hx T
      (r - v.gamma1) S G hG C hC

/-- The exact common-drift determinant factor in the finite Brownian formula. -/
theorem det_finiteDriftInterpolation_complex_endpoint {n : ℕ}
    (x z y : Fin n → ℝ) (c : ℝ) :
    (Matrix.of (fun i j : Fin n => finiteDriftInterpolation x c i
      ((z j : ℂ) + Complex.I * (y j : ℂ)))).det =
      finiteComplexGaussianDriftWeight x c z y *
        finiteComplexLagrangeDeterminant (fun i => (x i : ℂ)) (fun j => (z j : ℂ)) y := by
  simp only [finiteDriftInterpolation]
  rw [det_exp_shift_finiteLagrange]
  congr 1
  apply congrArg Complex.exp
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private def twoRowIncrement {n : ℕ} (φ : ℝ → ℝ) (y : Fin 2 → Fin n → ℝ) : ℝ :=
  ∑ i, (φ (y 1 i) - φ (y 0 i))

private theorem measurable_twoRowIncrement {n : ℕ} {φ : ℝ → ℝ}
    (hφ : Measurable φ) : Measurable (twoRowIncrement (n := n) φ) := by
  apply Finset.measurable_sum
  intro i _
  exact (hφ.comp ((measurable_pi_apply i).comp (measurable_pi_apply 1))).sub
    (hφ.comp ((measurable_pi_apply i).comp (measurable_pi_apply 0)))

private theorem norm_twoRowIncrement_le {n : ℕ} {φ : ℝ → ℝ} {M : ℝ}
    (hφM : ∀ z, ‖φ z‖ ≤ M) (y : Fin 2 → Fin n → ℝ) :
    ‖twoRowIncrement φ y‖ ≤ (n : ℝ) * (2 * M) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, 2 * M := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sub_le _ _).trans (by linarith [hφM (y 1 i), hφM (y 0 i)])
    _ = _ := by simp

private theorem twoRowIncrement_rowPerm {n : ℕ} (φ : ℝ → ℝ)
    (σ : Fin 2 → Equiv.Perm (Fin n)) (y : Fin 2 → Fin n → ℝ) :
    twoRowIncrement φ (finiteRowCoordinatePerm σ y) = twoRowIncrement φ y := by
  change (∑ i, (φ (y 1 (σ 1 i)) - φ (y 0 (σ 0 i)))) = _
  simp only [twoRowIncrement, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (σ 1) (fun i => φ (y 1 i)), Equiv.sum_comp (σ 0) (fun i => φ (y 0 i))]

/-- The literal finite Brownian representation for an increment at two
strictly positive times, before reducing unused columns. -/
theorem HasGaussianDysonTransitions.integral_increment_pow_eq_drift_det_of_pos
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    (s t T : Time) (hs : 0 < s) (hst : s < t) (hle : t ≤ T) (c : ℝ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (M : ℝ) (_hM : 0 ≤ M)
    (hφM : ∀ z, ‖φ z‖ ≤ M) (q : ℕ) :
    (↑(∫ ω, (∑ i, (φ ((Y t ω).val i - c * (t : ℝ)) -
      φ ((Y s ω).val i - c * (s : ℝ)))) ^ q ∂P) : ℂ) =
      ∫ p : Ω' × Ψ,
        finiteLinearStatisticIncrement (fun z => (φ z : ℂ)) s t
          (fun j u => x.val j + B (ℓ j) u p.1) ^ q *
          (Matrix.of (fun i j : Fin n => finiteDriftInterpolation x.val c i
            (((x.val j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂Q.prod R := by
  let τ : Fin 2 → Time := ![s,t]
  have hτ : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    exact hst)
  have hτpos : ∀ k, 0 < τ k := by intro k; fin_cases k <;> simp [τ, hs, hs.trans hst]
  have hτle : ∀ k, τ k ≤ T := by intro k; fin_cases k <;> simp [τ, hle, hst.le.trans hle]
  let G : (Fin 2 → Fin n → ℝ) → ℝ := fun y => twoRowIncrement φ y ^ q
  have hG : Measurable G := (measurable_twoRowIncrement hφ).pow_const q
  have hCG : ∀ y, ‖G y‖ ≤ ((n : ℝ) * (2 * M)) ^ q := by
    intro y
    exact (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (norm_twoRowIncrement_le hφM y) q)
  have h := hK.integral_grid_eq_complex_brownian_at_horizon hY hB hW x h0 ℓ κ hℓ hκ
    τ hτ hτpos T (hs.trans (hst.trans_le hle)) hτle c G hG _ hCG
    (fun σ y => congrArg (fun z : ℝ => z ^ q) (twoRowIncrement_rowPerm φ σ y))
  simp only [G, twoRowIncrement, τ, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  dsimp only
  rw [det_finiteDriftInterpolation_complex_endpoint]
  congr 1
  simp only [finiteLinearStatisticIncrement, Complex.ofReal_pow, Complex.ofReal_sum,
    Complex.ofReal_sub]

/-- The finite Brownian increment representation also includes s=0. Its
initial row is deterministic, and the supplied Brownian zero coordinates are
used only almost everywhere. -/
theorem HasGaussianDysonTransitions.integral_increment_pow_eq_drift_det
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    (s t T : Time) (hst : s < t) (hle : t ≤ T) (c : ℝ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : 0 ≤ M)
    (hφM : ∀ z, ‖φ z‖ ≤ M) (q : ℕ) :
    (↑(∫ ω, (∑ i, (φ ((Y t ω).val i - c * (t : ℝ)) -
      φ ((Y s ω).val i - c * (s : ℝ)))) ^ q ∂P) : ℂ) =
      ∫ p : Ω' × Ψ,
        finiteLinearStatisticIncrement (fun z => (φ z : ℂ)) s t
          (fun j u => x.val j + B (ℓ j) u p.1) ^ q *
          (Matrix.of (fun i j : Fin n => finiteDriftInterpolation x.val c i
            (((x.val j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂Q.prod R := by
  by_cases hs : s = 0
  · subst s
    let τ : Fin 1 → Time := fun _ => t
    have ht : 0 < t := hst
    let G : (Fin 2 → Fin n → ℝ) → ℝ := fun y => twoRowIncrement φ y ^ q
    have hG : Measurable G := (measurable_twoRowIncrement hφ).pow_const q
    have hCG : ∀ y, ‖G y‖ ≤ ((n : ℝ) * (2 * M)) ^ q := by
      intro y
      exact (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (norm_twoRowIncrement_le hφM y) q)
    have hsym : ∀ (σ : Fin 1 → Equiv.Perm (Fin n)) y,
        G (Fin.cons x.val (finiteRowCoordinatePerm σ y)) = G (Fin.cons x.val y) := by
      intro σ y
      apply congrArg (fun z : ℝ => z ^ q)
      change (∑ i, (φ (y 0 (σ 0 i)) - φ (x.val i))) = ∑ i, (φ (y 0 i) - φ (x.val i))
      simp only [Finset.sum_sub_distrib]
      rw [Equiv.sum_comp (σ 0) (fun i => φ (y 0 i))]
    have h := hK.integral_grid_with_initial_eq_complex_brownian_at_horizon hY hB hW x h0
      ℓ κ hℓ hκ τ (fun i j hij => False.elim (by omega)) (fun _ => ht) T
      (ht.trans_le hle) (fun _ => hle) c G hG _ hCG hsym
    refine Eq.trans ?_ (h.trans ?_)
    · apply congrArg Complex.ofReal
      apply integral_congr_ae
      filter_upwards [h0] with ω hω
      simp only [G, twoRowIncrement, τ, Fin.cons_zero, Fin.cons_one, hω,
        NNReal.coe_zero, mul_zero, sub_zero]
    · have hz : ∀ᵐ ω ∂Q, ∀ j : Fin n, B (ℓ j) 0 ω = 0 :=
        ae_all_iff.mpr fun j => (hB.1 (ℓ j)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero
      have hzprod : ∀ᵐ p : Ω' × Ψ ∂Q.prod R, ∀ j : Fin n, B (ℓ j) 0 p.1 = 0 :=
        Measure.quasiMeasurePreserving_fst.ae hz
      apply integral_congr_ae
      filter_upwards [hzprod] with p hp
      rw [det_finiteDriftInterpolation_complex_endpoint]
      simp only [G, twoRowIncrement, τ, Fin.cons_zero, Fin.cons_one,
        finiteLinearStatisticIncrement, hp, add_zero, Complex.ofReal_pow,
        Complex.ofReal_sum, Complex.ofReal_sub]
  · exact hK.integral_increment_pow_eq_drift_det_of_pos hY hB hW x h0 ℓ κ hℓ hκ
      s t T (pos_iff_ne_zero.mpr hs) hst hle c φ hφ M hM hφM q

/-- Lemma 4.7 in tuple form: the power of the actual shifted finite Dyson
linear-statistic increment is the sum of its selected principal determinant
terms. Time zero is included. No integrability premise remains. -/
theorem HasGaussianDysonTransitions.integral_increment_pow_eq_sum_subdeterminants
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    (s t T : Time) (hst : s < t) (hle : t ≤ T) (c : ℝ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : 0 ≤ M)
    (hφM : ∀ z, ‖φ z‖ ≤ M) (q : ℕ) :
    (↑(∫ ω, (∑ i, (φ ((Y t ω).val i - c * (t : ℝ)) -
      φ ((Y s ω).val i - c * (s : ℝ)))) ^ q ∂P) : ℂ) =
      ∑ f : Fin q → Fin n, ∫ p : Ω' × Ψ,
        finiteIncrementTupleWeight (fun z => (φ z : ℂ)) s t f (fun j u => x.val j + B (ℓ j) u p.1) *
          (Matrix.of (fun i j : {j : Fin n // j ∈ finiteIncrementSelectedSet f} =>
            finiteDriftInterpolation x.val c i
              (((x.val j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂Q.prod R := by
  refine (hK.integral_increment_pow_eq_drift_det hY hB hW x h0 ℓ κ hℓ hκ
    s t T hst hle c φ hφ M hM hφM q).trans ?_
  exact hB.integral_increment_pow_det_eq_sum_subdeterminants hW ℓ κ hℓ hκ
    x.property.injective s t T c (fun z => (φ z : ℂ))
    (Complex.continuous_ofReal.measurable.comp hφ) M hM
    (fun z => by simpa only [Complex.norm_real] using hφM z) q

/-- Direct finite-SDE consumer of the tuple expansion, in the original
Brownian filtration and including increments starting at zero. -/
theorem FiniteDysonSolution.integral_increment_pow_eq_sum_subdeterminants
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {D X : Particles Ω} {B : Particles Ω'} {W : Particles Ψ}
    {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution P F D 2 I a X) (hD : BrownianFamily P F D)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (e : Fin n ≃o I) (ha : StrictMono (fun i => a (e i)))
    (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    (s t T : Time) (hst : s < t) (hle : t ≤ T) (c : ℝ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : 0 ≤ M)
    (hφM : ∀ z, ‖φ z‖ ≤ M) (q : ℕ) :
    (↑(∫ ω, (∑ i, (φ (X (e i) t ω - c * (t : ℝ)) -
      φ (X (e i) s ω - c * (s : ℝ)))) ^ q ∂P) : ℂ) =
      ∑ f : Fin q → Fin n, ∫ p : Ω' × Ψ,
        finiteIncrementTupleWeight (fun z => (φ z : ℂ)) s t f (fun j u => a (e j) + B (ℓ j) u p.1) *
          (Matrix.of (fun i j : {j : Fin n // j ∈ finiteIncrementSelectedSet f} =>
            finiteDriftInterpolation (fun i => a (e i)) c i
              (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂Q.prod R := by
  let x₀ : StrictY n := ⟨fun i => a (e i), ha⟩
  have hstate : strictDysonState (fun i => a (e i)) = x₀ :=
    Subtype.ext (strictDysonState_val ha)
  have h0 : ∀ᵐ ω ∂P, finiteChamberProcess X e 0 ω = x₀ :=
    (hX.ae_finiteChamberProcess_initial hD e).mono fun ω hω => hω.trans hstate
  have h := (hX.hasGaussianDysonTransitions hD e).integral_increment_pow_eq_sum_subdeterminants
    (hX.adapted_finiteChamberProcess e) hB hW x₀ h0 ℓ κ hℓ hκ s t T hst hle
    c φ hφ M hM hφM q
  refine Eq.trans ?_ h
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards [hX.ae_finiteChamberProcess_val e] with ω hω
  rw [hω s, hω t]

/-- Source-facing Lemma 4.7 for the actual finite Dyson SDE, with literal
Definition 4.3 interpolation factors and the exact relative drift. -/
theorem FiniteDysonSolution.integral_increment_pow_eq_source_subdeterminants
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {D X : Particles Ω} {B : Particles Ω'} {W : Particles Ψ}
    {I : Finset ℤ} {a : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution P F D 2 I a X) (hD : BrownianFamily P F D)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (e : Fin n ≃o I) (ha : StrictMono (fun i => a (e i)))
    {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hmass : η.mass = countingMeasure I a)
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r)
    (hi : ∀ i, 0 < u.rootMeasure {a (e i)})
    (ℓ κ : Fin n → ℤ) (hℓ : Injective ℓ) (hκ : Injective κ)
    (s t T : Time) (hst : s < t) (hle : t ≤ T)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : 0 ≤ M)
    (hφM : ∀ z, ‖φ z‖ ≤ M) (q : ℕ) :
    (↑(∫ ω, (∑ i, (φ (X (e i) t ω - (r - v.gamma1) * (t : ℝ)) -
      φ (X (e i) s ω - (r - v.gamma1) * (s : ℝ)))) ^ q ∂P) : ℂ) =
      ∑ f : Fin q → Fin n, ∫ p : Ω' × Ψ,
        finiteIncrementTupleWeight (fun z => (φ z : ℂ)) s t f (fun j u => a (e j) + B (ℓ j) u p.1) *
          (Matrix.of (fun i j : {j : Fin n // j ∈ finiteIncrementSelectedSet f} =>
            sourceRootInterpolation u (a (e i)) (hi i)
              (((a (e j) + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (κ j) T p.2 : ℂ)))).det ∂Q.prod R := by
  have hm : η.mass = ∑ j, Measure.dirac (a (e j)) :=
    hmass.trans (configuration_ofTuple_mass_of_orderIso e a).symm
  simp_rw [sourceRootInterpolation_eq_finiteLagrange_of_naturalData v η hNat
    (fun i => a (e i)) hm u r hu]
  simpa only [finiteDriftInterpolation] using
    hX.integral_increment_pow_eq_sum_subdeterminants hD hB hW e ha ℓ κ hℓ hκ
      s t T hst hle (r - v.gamma1) φ hφ M hM hφM q

end InfiniteDyson
