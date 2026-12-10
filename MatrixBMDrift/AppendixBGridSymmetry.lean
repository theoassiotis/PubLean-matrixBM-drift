module

public import MatrixBMDrift.AppendixBDeterminantalOrdered
public import InfiniteDyson.FiniteGridFactorialMeasure
public import InfiniteDyson.FiniteGridFactorialAssembly

/-! The ordered/symmetric density bridge on the literal finite time-grid
configuration carrier. The density is arbitrary and may couple all rows. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory InfiniteDyson Set
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

/-- Independent permutations of the particle slots in each observed row. -/
def gridRowCoordinatePerm (J : Finset ℝ) {n : ℕ} (σ : J → Equiv.Perm (Fin n)) :
    (J → Fin n → ℝ) ≃ᵐ (J → Fin n → ℝ) where
  toFun y t := y t ∘ σ t
  invFun y t := y t ∘ (σ t).symm
  left_inv y := by funext t i; simp
  right_inv y := by funext t i; simp
  measurable_toFun := measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply (σ t i)).comp (measurable_pi_apply t)))
  measurable_invFun := measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply ((σ t).symm i)).comp (measurable_pi_apply t)))

/-- Full scalar-product reference, with one row for every observed time. -/
def gridProductReference (J : Finset ℝ) (n : ℕ) (μ : Measure ℝ) :
    Measure (J → Fin n → ℝ) := Measure.pi (fun _ : J => Measure.pi (fun _ : Fin n => μ))

/-- The product of the literal strict row chambers. -/
def gridStrictChamber (J : Finset ℝ) (n : ℕ) : Set (J → Fin n → ℝ) :=
  Set.univ.pi (fun _ => InterlacingDiffusions.strictChamber n)

/-- Ordered reference, with no row-factorial normalizers. -/
def gridOrderedReference (J : Finset ℝ) (n : ℕ) (μ : Measure ℝ) :
    Measure (J → Fin n → ℝ) :=
  Measure.pi (fun _ : J => (Measure.pi (fun _ : Fin n => μ)).restrict
    (InterlacingDiffusions.strictChamber n))

theorem gridOrderedReference_eq_restrict (J : Finset ℝ) (n : ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] :
    gridOrderedReference J n μ = (gridProductReference J n μ).restrict (gridStrictChamber J n) := by
  exact (Measure.restrict_pi_pi _ _).symm

theorem measurePreserving_gridRowCoordinatePerm (J : Finset ℝ) {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (σ : J → Equiv.Perm (Fin n)) :
    MeasurePreserving (gridRowCoordinatePerm J σ) (gridProductReference J n μ)
      (gridProductReference J n μ) := by
  exact measurePreserving_pi _ _ (fun t =>
    InterlacingDiffusions.measurePreserving_coordinatePerm μ (σ t))

private def gridPermutedChamber (J : Finset ℝ) {n : ℕ}
    (σ : J → Equiv.Perm (Fin n)) : Set (J → Fin n → ℝ) :=
  {y | ∀ t, StrictMono (y t ∘ σ t)}

private theorem measurableSet_gridStrictChamber (J : Finset ℝ) (n : ℕ) :
    MeasurableSet (gridStrictChamber J n) :=
  MeasurableSet.univ_pi (fun _ => InterlacingDiffusions.measurableSet_strictChamber n)

private theorem gridPermutedChamber_eq_preimage (J : Finset ℝ) {n : ℕ}
    (σ : J → Equiv.Perm (Fin n)) :
    gridPermutedChamber J σ = (gridRowCoordinatePerm J σ) ⁻¹' gridStrictChamber J n := by
  ext y
  simp [gridPermutedChamber, gridStrictChamber, gridRowCoordinatePerm,
    InterlacingDiffusions.strictChamber]

private theorem measurableSet_gridPermutedChamber (J : Finset ℝ) {n : ℕ}
    (σ : J → Equiv.Perm (Fin n)) : MeasurableSet (gridPermutedChamber J σ) := by
  rw [gridPermutedChamber_eq_preimage]
  exact (measurableSet_gridStrictChamber J n).preimage (gridRowCoordinatePerm J σ).measurable

private theorem pairwise_disjoint_gridPermutedChamber (J : Finset ℝ) (n : ℕ) :
    Pairwise (fun σ τ : J → Equiv.Perm (Fin n) =>
      Disjoint (gridPermutedChamber J σ) (gridPermutedChamber J τ)) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro y hσ hτ
  apply hστ
  funext t
  by_contra hne
  exact Set.disjoint_left.mp (InterlacingDiffusions.pairwise_disjoint_permutedStrictChamber n hne)
    (hσ t) (hτ t)

private theorem iUnion_gridPermutedChamber (J : Finset ℝ) (n : ℕ) :
    (⋃ σ : J → Equiv.Perm (Fin n), gridPermutedChamber J σ) =
      {y | ∀ t, Function.Injective (y t)} := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, gridPermutedChamber]
  constructor
  · rintro ⟨σ, hσ⟩ t
    exact InterlacingDiffusions.injective_of_mem_permutedStrictChamber (hσ t)
  · intro h
    refine ⟨fun t => Tuple.sort (y t), fun t => ?_⟩
    exact (Tuple.monotone_sort (y t)).strictMono_of_injective
      ((h t).comp (Tuple.sort (y t)).injective)

/-- Simultaneous diffuse chamber partition. Exactly one factor n! occurs
for each observed row, including the empty-grid and zero-particle cases. -/
theorem lintegral_gridProduct_eq_factorial_pow_mul_ordered (J : Finset ℝ) {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (H : (J → Fin n → ℝ) → ℝ≥0∞)
    (hsymm : ∀ (σ : J → Equiv.Perm (Fin n)) y, H (fun t => y t ∘ σ t) = H y) :
    (∫⁻ y, H y ∂gridProductReference J n μ) =
      (n.factorial : ℝ≥0∞) ^ J.card * ∫⁻ y, H y ∂gridOrderedReference J n μ := by
  have hcover : ∀ᵐ y ∂gridProductReference J n μ,
      y ∈ ⋃ σ : J → Equiv.Perm (Fin n), gridPermutedChamber J σ := by
    rw [iUnion_gridPermutedChamber]
    apply Filter.eventually_all.mpr
    intro t
    exact (Measure.quasiMeasurePreserving_eval (fun _ : J =>
      Measure.pi (fun _ : Fin n => μ)) t).ae (InterlacingDiffusions.ae_injective_tuple μ n)
  have hp (σ : J → Equiv.Perm (Fin n)) :
      (∫⁻ y in gridPermutedChamber J σ, H y ∂gridProductReference J n μ) =
        ∫⁻ y in gridStrictChamber J n, H y ∂gridProductReference J n μ := by
    have he := (measurePreserving_gridRowCoordinatePerm J μ σ).setLIntegral_comp_preimage_emb
      (gridRowCoordinatePerm J σ).measurableEmbedding H (gridStrictChamber J n)
    rw [← gridPermutedChamber_eq_preimage] at he
    change (∫⁻ y in gridPermutedChamber J σ, H (fun t => y t ∘ σ t)
      ∂gridProductReference J n μ) = _ at he
    simpa only [hsymm σ] using he
  calc
    _ = ∫⁻ y in ⋃ σ : J → Equiv.Perm (Fin n), gridPermutedChamber J σ,
        H y ∂gridProductReference J n μ := by rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ∑' σ : J → Equiv.Perm (Fin n),
        ∫⁻ y in gridPermutedChamber J σ, H y ∂gridProductReference J n μ :=
      lintegral_iUnion (measurableSet_gridPermutedChamber J)
        (pairwise_disjoint_gridPermutedChamber J n) H
    _ = _ := by
      simp [hp, tsum_fintype, Fintype.card_perm,
        nsmul_eq_mul, gridOrderedReference_eq_restrict]

/-- Row symmetry transfers almost-everywhere nonnegativity from the
ordered carrier to the full product carrier. -/
theorem nonneg_ae_gridProduct_of_ordered (J : Finset ℝ) {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : (J → Fin n → ℝ) → ℝ) (hF : Measurable F)
    (hsymm : ∀ (σ : J → Equiv.Perm (Fin n)) y, F (fun t => y t ∘ σ t) = F y)
    (hnonneg : ∀ᵐ y ∂gridOrderedReference J n μ, 0 ≤ F y) :
    ∀ᵐ y ∂gridProductReference J n μ, 0 ≤ F y := by
  have hz : (∫⁻ y, ENNReal.ofReal (-F y) ∂gridOrderedReference J n μ) = 0 := by
    apply (lintegral_eq_zero_iff hF.neg.ennreal_ofReal).mpr
    filter_upwards [hnonneg] with y hy
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hy)
  have hc := lintegral_gridProduct_eq_factorial_pow_mul_ordered J μ
    (fun y => ENNReal.ofReal (-F y)) (fun σ y => by rw [hsymm])
  rw [hz, mul_zero] at hc
  have hae := (lintegral_eq_zero_iff hF.neg.ennreal_ofReal).mp hc
  filter_upwards [hae] with y hy
  exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hy)

/-- A measurable row-symmetric density integrable on the ordered carrier
is integrable on the full product carrier. -/
theorem integrable_gridProduct_of_ordered (J : Finset ℝ) {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : (J → Fin n → ℝ) → ℝ) (hF : Measurable F)
    (hsymm : ∀ (σ : J → Equiv.Perm (Fin n)) y, F (fun t => y t ∘ σ t) = F y)
    (hint : Integrable F (gridOrderedReference J n μ)) :
    Integrable F (gridProductReference J n μ) := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  rw [lintegral_gridProduct_eq_factorial_pow_mul_ordered J μ
    (fun y => ENNReal.ofReal ‖F y‖) (fun σ y => by rw [hsymm])]
  exact ENNReal.mul_lt_top (by simp)
    ((hasFiniteIntegral_iff_norm F).mp hint.hasFiniteIntegral)

/-- Actual ordered law of an arbitrary row-symmetric full-grid density. -/
def gridOrderedLaw (J : Finset ℝ) {n : ℕ} (μ : Measure ℝ)
    (F : (J → Fin n → ℝ) → ℝ) : Measure (J → Fin n → ℝ) :=
  (gridOrderedReference J n μ).withDensity (fun y => ENNReal.ofReal (F y))

/-- Symmetric law: one factor n! for every observed row. -/
def gridSymmetricLaw (J : Finset ℝ) {n : ℕ} (μ : Measure ℝ)
    (F : (J → Fin n → ℝ) → ℝ) : Measure (J → Fin n → ℝ) :=
  (gridProductReference J n μ).withDensity
    (fun y => ENNReal.ofReal (F y / (n.factorial : ℝ) ^ J.card))

/-- The upstream finite-grid factorial observable forgets each row's slot order. -/
theorem factorialCount_finiteGrid_rowPermInvariant (J : Finset ℝ) {n : ℕ}
    (σ : J → Equiv.Perm (Fin n)) (y : J → Fin n → ℝ)
    (l : ℕ) (A : Set (Fin l → J × ℝ)) :
    factorialCount J (finiteGridConfigurationPath J (fun t => y t ∘ σ t)) l A =
      factorialCount J (finiteGridConfigurationPath J y) l A := by
  let E : (J × Fin n) ≃ (J × Fin n) :=
    { toFun p := (p.1, σ p.1 p.2)
      invFun p := (p.1, (σ p.1).symm p.2)
      left_inv p := by simp
      right_inv p := by simp }
  rw [factorialCount_finiteGrid_eq_sum, factorialCount_finiteGrid_eq_sum]
  exact Equiv.sum_comp ((Equiv.refl (Fin l)).embeddingCongr E)
    (fun e : Fin l ↪ J × Fin n =>
      if (fun i => ((e i).1, y (e i).1 (e i).2)) ∈ A then (1 : ℝ≥0∞) else 0)

/-- Ordered and symmetrized full-grid densities give the same expected
factorial measures on the unchanged InfiniteDyson configuration carrier. -/
theorem expectedFactorialMeasure_gridOrderedLaw_eq_gridSymmetricLaw (J : Finset ℝ) {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : (J → Fin n → ℝ) → ℝ) (hF : Measurable F)
    (hsymm : ∀ (σ : J → Equiv.Perm (Fin n)) y, F (fun t => y t ∘ σ t) = F y)
    (l : ℕ) :
    expectedFactorialMeasure ((gridOrderedLaw J μ F).map (finiteGridConfigurationPath J)) J l =
      expectedFactorialMeasure ((gridSymmetricLaw J μ F).map (finiteGridConfigurationPath J)) J l := by
  ext A hA
  rw [expectedFactorialMeasure_apply _ _ _ hA, expectedFactorialMeasure_apply _ _ _ hA,
    lintegral_map (measurable_factorialCount J l hA) (measurable_finiteGridConfigurationPath J n),
    lintegral_map (measurable_factorialCount J l hA) (measurable_finiteGridConfigurationPath J n)]
  have hcount : Measurable (fun y : J → Fin n → ℝ =>
      factorialCount J (finiteGridConfigurationPath J y) l A) :=
    (measurable_factorialCount J l hA).comp (measurable_finiteGridConfigurationPath J n)
  rw [gridOrderedLaw, gridSymmetricLaw,
    lintegral_withDensity_eq_lintegral_mul _ hF.ennreal_ofReal hcount,
    lintegral_withDensity_eq_lintegral_mul _ (hF.div_const _).ennreal_ofReal hcount]
  let H (y : J → Fin n → ℝ) :=
    ENNReal.ofReal (F y) * factorialCount J (finiteGridConfigurationPath J y) l A
  have hs (σ : J → Equiv.Perm (Fin n)) (y : J → Fin n → ℝ) :
      H (fun t => y t ∘ σ t) = H y := by
    dsimp [H]
    rw [hsymm, factorialCount_finiteGrid_rowPermInvariant]
  have hc := lintegral_gridProduct_eq_factorial_pow_mul_ordered J μ H hs
  have hp : (0 : ℝ) < (n.factorial : ℝ) ^ J.card := by positivity
  have hd (y : J → Fin n → ℝ) :
      ENNReal.ofReal (F y / (n.factorial : ℝ) ^ J.card) *
        factorialCount J (finiteGridConfigurationPath J y) l A =
        ((n.factorial : ℝ≥0∞) ^ J.card)⁻¹ * H y := by
    rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, div_eq_mul_inv]
    dsimp [H]
    ac_rfl
  simp only [Pi.mul_apply]
  simp_rw [hd]
  rw [lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero]), hc,
    ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

end MatrixBMDrift.AppendixB
