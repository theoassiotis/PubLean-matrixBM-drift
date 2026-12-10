module

public import MatrixBMDrift.AppendixBVariableGridMarginal
public import MatrixBMDrift.AppendixBGridFactorial

/-! Ordering and symmetrization on finite grids with mark-dependent row widths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory InfiniteDyson Set
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- Independent permutations of the particle slots in each observed row. -/
def variableGridRowCoordinatePerm (J : Finset ℝ) (capacity : J → ℕ) (σ : (t : J) → Equiv.Perm (Fin (capacity t))) :
    ((t : J) → Fin (capacity t) → ℝ) ≃ᵐ ((t : J) → Fin (capacity t) → ℝ) where
  toFun y t := y t ∘ σ t
  invFun y t := y t ∘ (σ t).symm
  left_inv y := by funext t i; simp
  right_inv y := by funext t i; simp
  measurable_toFun := measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply (σ t i)).comp (measurable_pi_apply t)))
  measurable_invFun := measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply ((σ t).symm i)).comp (measurable_pi_apply t)))

/-- The product of the literal strict row chambers. -/
def variableGridStrictChamber (J : Finset ℝ) (capacity : J → ℕ) : Set ((t : J) → Fin (capacity t) → ℝ) :=
  Set.univ.pi (fun t => InterlacingDiffusions.strictChamber (capacity t))

/-- Ordered reference, with no row-factorial normalizers. -/
def variableGridOrderedReference (J : Finset ℝ) (capacity : J → ℕ) (μ : Measure ℝ) :
    Measure ((t : J) → Fin (capacity t) → ℝ) :=
  Measure.pi (fun t : J => (Measure.pi (fun _ : Fin (capacity t) => μ)).restrict
    (InterlacingDiffusions.strictChamber (capacity t)))

theorem variableGridOrderedReference_eq_restrict (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] :
    variableGridOrderedReference J capacity μ = (variableGridProductReference capacity μ).restrict (variableGridStrictChamber J capacity) := by
  exact (Measure.restrict_pi_pi _ _).symm

theorem measurePreserving_variableGridRowCoordinatePerm (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] (σ : (t : J) → Equiv.Perm (Fin (capacity t))) :
    MeasurePreserving (variableGridRowCoordinatePerm J capacity σ) (variableGridProductReference capacity μ)
      (variableGridProductReference capacity μ) := by
  exact measurePreserving_pi _ _ (fun t =>
    InterlacingDiffusions.measurePreserving_coordinatePerm μ (σ t))

private def variableGridPermutedChamber (J : Finset ℝ) (capacity : J → ℕ)
    (σ : (t : J) → Equiv.Perm (Fin (capacity t))) : Set ((t : J) → Fin (capacity t) → ℝ) :=
  {y | ∀ t, StrictMono (y t ∘ σ t)}

private theorem measurableSet_variableGridStrictChamber (J : Finset ℝ) (capacity : J → ℕ) :
    MeasurableSet (variableGridStrictChamber J capacity) :=
  MeasurableSet.univ_pi (fun t => InterlacingDiffusions.measurableSet_strictChamber (capacity t))

private theorem variableGridPermutedChamber_eq_preimage (J : Finset ℝ) (capacity : J → ℕ)
    (σ : (t : J) → Equiv.Perm (Fin (capacity t))) :
    variableGridPermutedChamber J capacity σ = (variableGridRowCoordinatePerm J capacity σ) ⁻¹' variableGridStrictChamber J capacity := by
  ext y
  simp [variableGridPermutedChamber, variableGridStrictChamber, variableGridRowCoordinatePerm,
    InterlacingDiffusions.strictChamber]

private theorem measurableSet_variableGridPermutedChamber (J : Finset ℝ) (capacity : J → ℕ)
    (σ : (t : J) → Equiv.Perm (Fin (capacity t))) : MeasurableSet (variableGridPermutedChamber J capacity σ) := by
  rw [variableGridPermutedChamber_eq_preimage]
  exact (measurableSet_variableGridStrictChamber J capacity).preimage (variableGridRowCoordinatePerm J capacity σ).measurable

private theorem pairwise_disjoint_variableGridPermutedChamber (J : Finset ℝ) (capacity : J → ℕ) :
    Pairwise (fun σ τ : (t : J) → Equiv.Perm (Fin (capacity t)) =>
      Disjoint (variableGridPermutedChamber J capacity σ) (variableGridPermutedChamber J capacity τ)) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro y hσ hτ
  apply hστ
  funext t
  by_contra hne
  exact Set.disjoint_left.mp (InterlacingDiffusions.pairwise_disjoint_permutedStrictChamber (capacity t) hne)
    (hσ t) (hτ t)

private theorem iUnion_variableGridPermutedChamber (J : Finset ℝ) (capacity : J → ℕ) :
    (⋃ σ : (t : J) → Equiv.Perm (Fin (capacity t)), variableGridPermutedChamber J capacity σ) =
      {y | ∀ t, Function.Injective (y t)} := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, variableGridPermutedChamber]
  constructor
  · rintro ⟨σ, hσ⟩ t
    exact InterlacingDiffusions.injective_of_mem_permutedStrictChamber (hσ t)
  · intro h
    refine ⟨fun t => Tuple.sort (y t), fun t => ?_⟩
    exact (Tuple.monotone_sort (y t)).strictMono_of_injective
      ((h t).comp (Tuple.sort (y t)).injective)

/-- Simultaneous diffuse chamber partition. Each row contributes its width factorial, including empty grids and rows. -/
theorem lintegral_variableGridProduct_eq_factorial_mul_ordered (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (H : ((t : J) → Fin (capacity t) → ℝ) → ℝ≥0∞)
    (hsymm : ∀ (σ : (t : J) → Equiv.Perm (Fin (capacity t))) y, H (fun t => y t ∘ σ t) = H y) :
    (∫⁻ y, H y ∂variableGridProductReference capacity μ) =
      (∏ a : J, ((capacity a).factorial : ℝ≥0∞)) * ∫⁻ y, H y ∂variableGridOrderedReference J capacity μ := by
  have hcover : ∀ᵐ y ∂variableGridProductReference capacity μ,
      y ∈ ⋃ σ : (t : J) → Equiv.Perm (Fin (capacity t)), variableGridPermutedChamber J capacity σ := by
    rw [iUnion_variableGridPermutedChamber]
    apply Filter.eventually_all.mpr
    intro t
    exact (Measure.quasiMeasurePreserving_eval (fun a : J =>
      Measure.pi (fun _ : Fin (capacity a) => μ)) t).ae
      (InterlacingDiffusions.ae_injective_tuple μ (capacity t))
  have hp (σ : (t : J) → Equiv.Perm (Fin (capacity t))) :
      (∫⁻ y in variableGridPermutedChamber J capacity σ, H y ∂variableGridProductReference capacity μ) =
        ∫⁻ y in variableGridStrictChamber J capacity, H y ∂variableGridProductReference capacity μ := by
    have he := (measurePreserving_variableGridRowCoordinatePerm J capacity μ σ).setLIntegral_comp_preimage_emb
      (variableGridRowCoordinatePerm J capacity σ).measurableEmbedding H (variableGridStrictChamber J capacity)
    rw [← variableGridPermutedChamber_eq_preimage] at he
    change (∫⁻ y in variableGridPermutedChamber J capacity σ, H (fun t => y t ∘ σ t)
      ∂variableGridProductReference capacity μ) = _ at he
    simpa only [hsymm σ] using he
  calc
    _ = ∫⁻ y in ⋃ σ : (t : J) → Equiv.Perm (Fin (capacity t)), variableGridPermutedChamber J capacity σ,
        H y ∂variableGridProductReference capacity μ := by rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ∑' σ : (t : J) → Equiv.Perm (Fin (capacity t)),
        ∫⁻ y in variableGridPermutedChamber J capacity σ, H y ∂variableGridProductReference capacity μ :=
      lintegral_iUnion (measurableSet_variableGridPermutedChamber J capacity)
        (pairwise_disjoint_variableGridPermutedChamber J capacity) H
    _ = _ := by
      simp [hp, tsum_fintype, Fintype.card_pi, Fintype.card_perm,
        nsmul_eq_mul, variableGridOrderedReference_eq_restrict]

/-- Row symmetry transfers almost-everywhere nonnegativity from the
ordered carrier to the full product carrier. -/
theorem nonneg_ae_variableGridProduct_of_ordered (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : ((t : J) → Fin (capacity t) → ℝ) → ℝ) (hF : Measurable F)
    (hsymm : ∀ (σ : (t : J) → Equiv.Perm (Fin (capacity t))) y, F (fun t => y t ∘ σ t) = F y)
    (hnonneg : ∀ᵐ y ∂variableGridOrderedReference J capacity μ, 0 ≤ F y) :
    ∀ᵐ y ∂variableGridProductReference capacity μ, 0 ≤ F y := by
  have hz : (∫⁻ y, ENNReal.ofReal (-F y) ∂variableGridOrderedReference J capacity μ) = 0 := by
    apply (lintegral_eq_zero_iff hF.neg.ennreal_ofReal).mpr
    filter_upwards [hnonneg] with y hy
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hy)
  have hc := lintegral_variableGridProduct_eq_factorial_mul_ordered J capacity μ
    (fun y => ENNReal.ofReal (-F y)) (fun σ y => by rw [hsymm])
  rw [hz, mul_zero] at hc
  have hae := (lintegral_eq_zero_iff hF.neg.ennreal_ofReal).mp hc
  filter_upwards [hae] with y hy
  exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hy)

/-- A measurable row-symmetric density integrable on the ordered carrier
is integrable on the full product carrier. -/
theorem integrable_variableGridProduct_of_ordered (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : ((t : J) → Fin (capacity t) → ℝ) → ℝ) (hF : Measurable F)
    (hsymm : ∀ (σ : (t : J) → Equiv.Perm (Fin (capacity t))) y, F (fun t => y t ∘ σ t) = F y)
    (hint : Integrable F (variableGridOrderedReference J capacity μ)) :
    Integrable F (variableGridProductReference capacity μ) := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  rw [lintegral_variableGridProduct_eq_factorial_mul_ordered J capacity μ
    (fun y => ENNReal.ofReal ‖F y‖) (fun σ y => by rw [hsymm])]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top (by simp)))
    ((hasFiniteIntegral_iff_norm F).mp hint.hasFiniteIntegral)

/-- Actual ordered law of an arbitrary row-symmetric full-grid density. -/
def variableGridOrderedLaw (J : Finset ℝ) (capacity : J → ℕ) (μ : Measure ℝ)
    (F : ((t : J) → Fin (capacity t) → ℝ) → ℝ) : Measure ((t : J) → Fin (capacity t) → ℝ) :=
  (variableGridOrderedReference J capacity μ).withDensity (fun y => ENNReal.ofReal (F y))

/-- The upstream finite-grid factorial observable forgets each row's slot order. -/
theorem factorialCount_dependentGrid_rowPermInvariant (J : Finset ℝ) (capacity : J → ℕ)
    (σ : (t : J) → Equiv.Perm (Fin (capacity t))) (y : (t : J) → Fin (capacity t) → ℝ)
    (l : ℕ) (A : Set (Fin l → J × ℝ)) :
    factorialCount J (dependentGridConfigurationPath J capacity (fun t => y t ∘ σ t)) l A =
      factorialCount J (dependentGridConfigurationPath J capacity y) l A := by
  let E : (Σ a : J, Fin (capacity a)) ≃ (Σ a : J, Fin (capacity a)) :=
    Equiv.sigmaCongrRight σ
  rw [factorialCount_dependentGrid_eq_sum, factorialCount_dependentGrid_eq_sum]
  exact Equiv.sum_comp ((Equiv.refl (Fin l)).embeddingCongr E)
    (fun e : Fin l ↪ (Σ a : J, Fin (capacity a)) =>
      if (fun i => ((e i).1, y (e i).1 (e i).2)) ∈ A then (1 : ℝ≥0∞) else 0)

/-- Ordered and symmetrized full-grid densities give the same expected
factorial measures on the unchanged InfiniteDyson configuration carrier. -/
theorem expectedFactorialMeasure_variableGridOrderedLaw_eq_variableGridSymmetricLaw (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : ((t : J) → Fin (capacity t) → ℝ) → ℝ) (hF : Measurable F)
    (hsymm : ∀ (σ : (t : J) → Equiv.Perm (Fin (capacity t))) y, F (fun t => y t ∘ σ t) = F y)
    (l : ℕ) :
    expectedFactorialMeasure ((variableGridOrderedLaw J capacity μ F).map (dependentGridConfigurationPath J capacity)) J l =
      expectedFactorialMeasure ((variableGridSymmetricLaw capacity μ F).map (dependentGridConfigurationPath J capacity)) J l := by
  ext A hA
  rw [expectedFactorialMeasure_apply _ _ _ hA, expectedFactorialMeasure_apply _ _ _ hA,
    lintegral_map (measurable_factorialCount J l hA) (measurable_dependentGridConfigurationPath J capacity),
    lintegral_map (measurable_factorialCount J l hA) (measurable_dependentGridConfigurationPath J capacity)]
  have hcount : Measurable (fun y : (t : J) → Fin (capacity t) → ℝ =>
      factorialCount J (dependentGridConfigurationPath J capacity y) l A) :=
    (measurable_factorialCount J l hA).comp (measurable_dependentGridConfigurationPath J capacity)
  rw [variableGridOrderedLaw, variableGridSymmetricLaw,
    lintegral_withDensity_eq_lintegral_mul _ hF.ennreal_ofReal hcount,
    lintegral_withDensity_eq_lintegral_mul _ (hF.div_const _).ennreal_ofReal hcount]
  let H (y : (t : J) → Fin (capacity t) → ℝ) :=
    ENNReal.ofReal (F y) * factorialCount J (dependentGridConfigurationPath J capacity y) l A
  have hs (σ : (t : J) → Equiv.Perm (Fin (capacity t))) (y : (t : J) → Fin (capacity t) → ℝ) :
      H (fun t => y t ∘ σ t) = H y := by
    dsimp [H]
    rw [hsymm, factorialCount_dependentGrid_rowPermInvariant]
  have hc := lintegral_variableGridProduct_eq_factorial_mul_ordered J capacity μ H hs
  have hp : 0 < variableGridNormalization capacity := variableGridNormalization_pos capacity
  have hd (y : (t : J) → Fin (capacity t) → ℝ) :
      ENNReal.ofReal (F y / variableGridNormalization capacity) *
        factorialCount J (dependentGridConfigurationPath J capacity y) l A =
        ((∏ a : J, ((capacity a).factorial : ℝ≥0∞)))⁻¹ * H y := by
    rw [ENNReal.ofReal_div_of_pos hp, variableGridNormalization, ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      div_eq_mul_inv]
    simp only [ENNReal.ofReal_natCast, H]
    ac_rfl
  have hne : (∏ a : J, ((capacity a).factorial : ℝ≥0∞)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by simp [Nat.factorial_ne_zero]
  have htop : (∏ a : J, ((capacity a).factorial : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.prod_ne_top (by simp)
  simp only [Pi.mul_apply]
  simp_rw [hd]
  rw [lintegral_const_mul' _ _ (by simpa using hne), hc,
    ← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul]

end MatrixBMDrift.AppendixB
