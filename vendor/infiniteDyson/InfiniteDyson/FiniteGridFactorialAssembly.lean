module

public import InfiniteDyson.FiniteGridFactorialMeasure
public import InfiniteDyson.FiniteGaussianFactorialSlice

/-! Finite labelled factorial sums and exact chronological slice assembly. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Classical Topology
namespace InfiniteDyson

theorem factorialCount_congr_observations (J : Finset ℝ) {x y : ℝ → Configuration}
    (hxy : ∀ t : J, x t = y t) (r : ℕ) (A : Set (Fin r → J × ℝ)) :
    factorialCount J x r A = factorialCount J y r A := by
  let H (w : J → Configuration) : ℝ≥0∞ :=
    ∑' e : Fin r ↪ {a : (J × ℝ) × ℕ // (a.2 : ℝ≥0∞) < (w a.1.1).mass {a.1.2}},
      if (fun i => (e i).val.1) ∈ A then 1 else 0
  exact congrArg H (funext hxy)

/-- Literal finite labelled factorial sum, with chronological rows. -/
def finiteGridFactorialSum {m n r : ℕ} {T : Type*} (τ : Fin m → T)
    (g : (Fin r → T × ℝ) → ℝ) (y : Fin m → Fin n → ℝ) : ℝ :=
  ∑ e : Fin r ↪ Fin m × Fin n, g (fun i => (τ (e i).1, y (e i).1 (e i).2))

theorem measurable_finiteGridFactorialSum {m n r : ℕ} {T : Type*} [MeasurableSpace T]
    (τ : Fin m → T) (g : (Fin r → T × ℝ) → ℝ) (hg : Measurable g) :
    Measurable (finiteGridFactorialSum (n := n) τ g) := by
  apply Finset.measurable_sum
  intro e _
  exact hg.comp (measurable_pi_iff.mpr fun i => measurable_const.prodMk
    ((measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1)))

theorem finiteGridFactorialSum_bound {m n r : ℕ} {T : Type*}
    (τ : Fin m → T) (g : (Fin r → T × ℝ) → ℝ) {C : ℝ}
    (hC : ∀ u, ‖g u‖ ≤ C) (y : Fin m → Fin n → ℝ) :
    ‖finiteGridFactorialSum τ g y‖ ≤ (Fintype.card (Fin r ↪ Fin m × Fin n) : ℝ) * C := by
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (fun e _ => hC _)).trans_eq (by simp)

theorem finiteGridFactorialSum_rowPermInvariant {m n r : ℕ} {T : Type*}
    (τ : Fin m → T) (g : (Fin r → T × ℝ) → ℝ)
    (σ : Fin m → Equiv.Perm (Fin n)) (y : Fin m → Fin n → ℝ) :
    finiteGridFactorialSum τ g (finiteRowCoordinatePerm σ y) = finiteGridFactorialSum τ g y := by
  let E : (Fin m × Fin n) ≃ (Fin m × Fin n) :=
    { toFun p := (p.1, σ p.1 p.2)
      invFun p := (p.1, (σ p.1).symm p.2)
      left_inv p := by simp
      right_inv p := by simp }
  exact Equiv.sum_comp ((Equiv.refl (Fin r)).embeddingCongr E)
    (fun e : Fin r ↪ Fin m × Fin n => g (fun i => (τ (e i).1, y (e i).1 (e i).2)))

/-- Summing compatible fixed-time slices counts every slot injection once. -/
theorem finiteGridFactorialSum_eq_sum_slices {m n r : ℕ} {T : Type*}
    (τ : Fin m → T) (g : (Fin r → T × ℝ) → ℝ) (y : Fin m → Fin n → ℝ) :
    finiteGridFactorialSum τ g y =
      ∑ ℓ : Fin r → Fin m, ∑ e : Fin r ↪ Fin m × Fin n,
        if ∀ i, (e i).1 = ℓ i then g (fun i => (τ (ℓ i), y (e i).1 (e i).2)) else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have he (ℓ : Fin r → Fin m) : (∀ i, (e i).1 = ℓ i) ↔ ℓ = fun i => (e i).1 := by
    exact ⟨fun h => (funext h).symm, fun h i => by rw [h]⟩
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]

/-- Reference integration is the actual expected finite labelled sum once
all exact fixed-time Gaussian slices have been identified. -/
theorem lintegral_reference_eq_finiteGridFactorialSum
    (hSlice : FiniteGaussianFactorialSliceInput)
    {n m r : ℕ} (a : Fin n → ℝ) (ha : StrictMono a)
    (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k)
    (J : Finset ℝ) (τ : Fin m ≃ J) (K : CorrelationKernel)
    (hK : ∀ s q : J, Continuous (fun p : ℝ × ℝ => K s p.1 q p.2))
    (hdet : ∀ ℓ z, correlationDet K J r (fun i => (τ (ℓ i), z i)) =
      finiteGaussianSliceDet a t ℓ z)
    (g : (Fin r → J × ℝ) → ℝ) (hg : Measurable g)
    (hg0 : ∀ u, 0 ≤ g u) (C : ℝ) (hC : ∀ u, ‖g u‖ ≤ C) :
    (∫⁻ u, ENNReal.ofReal (g u) * ENNReal.ofReal (correlationDet K J r u).re
      ∂spaceTimeReference J r) =
      ENNReal.ofReal (∫ y, finiteGaussianFullGridDensity a (finiteGridElapsed t) y *
        finiteGridFactorialSum τ g y) := by
  let gs (ℓ : Fin r → Fin m) (z : Fin r → ℝ) := g (fun i => (τ (ℓ i), z i))
  have hgs (ℓ : Fin r → Fin m) : Measurable (gs ℓ) :=
    hg.comp (measurable_pi_iff.mpr fun i => measurable_const.prodMk (measurable_pi_apply i))
  have hsi (ℓ : Fin r → Fin m) := hSlice a ha t ht hpos r ℓ
  have hprod (ℓ : Fin r → Fin m) : Integrable (fun z =>
      gs ℓ z * (finiteGaussianSliceDet a t ℓ z).re) :=
    (hsi ℓ).2.1.bdd_mul (hgs ℓ).aestronglyMeasurable
      (Eventually.of_forall fun z => hC _)
  have hnonneg (ℓ : Fin r → Fin m) : 0 ≤ ∫ z,
      gs ℓ z * (finiteGaussianSliceDet a t ℓ z).re :=
    integral_nonneg fun z => mul_nonneg (hg0 _) ((hsi ℓ).1 z).2
  let Gs (ℓ : Fin r → Fin m) (y : Fin m → Fin n → ℝ) :=
    ∑ e : Fin r ↪ Fin m × Fin n,
      if ∀ i, (e i).1 = ℓ i then gs ℓ (fun i => y (e i).1 (e i).2) else 0
  have hGsm (ℓ : Fin r → Fin m) : Measurable (Gs ℓ) := by
    apply Finset.measurable_sum
    intro e _
    by_cases he : ∀ i, (e i).1 = ℓ i
    · simp only [ite_eq_left he]
      apply (hgs ℓ).comp
      exact measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1)
    · simp only [ite_eq_right he]
      exact measurable_const
  have hGsb (ℓ : Fin r → Fin m) (y : Fin m → Fin n → ℝ) :
      ‖Gs ℓ y‖ ≤ (Fintype.card (Fin r ↪ Fin m × Fin n) : ℝ) * max C 0 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _e : Fin r ↪ Fin m × Fin n, max C 0 := Finset.sum_le_sum fun e _ => ?_
      _ = _ := by simp
    split_ifs
    · exact (hC _).trans (le_max_left _ _)
    · simpa only [norm_zero] using le_max_right C 0
  have hGsi (ℓ : Fin r → Fin m) : Integrable (fun y =>
      finiteGaussianFullGridDensity a (finiteGridElapsed t) y * Gs ℓ y) := by
    simpa only [mul_comm] using integrable_finiteGaussianFullGridDensity_bounded a
      (finiteGridElapsed t) (finiteGridElapsed_ne_zero ht hpos) (Gs ℓ) (hGsm ℓ) _ (hGsb ℓ)
  have hH : Measurable (fun u => ENNReal.ofReal (g u) *
      ENNReal.ofReal (correlationDet K J r u).re) :=
    hg.ennreal_ofReal.mul ((Complex.continuous_re.comp
      (continuous_correlationDet_of_slices hK r)).measurable.ennreal_ofReal)
  rw [lintegral_spaceTimeReference_eq_sum_timeVectors J r _ hH]
  let E : (Fin r → Fin m) ≃ (Fin r → J) := Equiv.piCongrRight fun _ => τ
  rw [← Equiv.sum_comp E]
  calc
    _ = ∑ ℓ : Fin r → Fin m, ENNReal.ofReal (∫ z,
        gs ℓ z * (finiteGaussianSliceDet a t ℓ z).re) := by
      apply Finset.sum_congr rfl
      intro ℓ _
      change (∫⁻ z, ENNReal.ofReal (gs ℓ z) *
        ENNReal.ofReal (correlationDet K J r (fun i => (τ (ℓ i), z i))).re) = _
      simp_rw [hdet]
      rw [ofReal_integral_eq_lintegral_ofReal (hprod ℓ)
        (Eventually.of_forall fun z => mul_nonneg (hg0 _) ((hsi ℓ).1 z).2)]
      apply lintegral_congr
      intro z
      exact (ENNReal.ofReal_mul (hg0 _)).symm
    _ = ENNReal.ofReal (∑ ℓ : Fin r → Fin m, ∫ z,
        gs ℓ z * (finiteGaussianSliceDet a t ℓ z).re) :=
      (ENNReal.ofReal_sum_of_nonneg fun ℓ _ => hnonneg ℓ).symm
    _ = ENNReal.ofReal (∑ ℓ : Fin r → Fin m, ∫ y,
        finiteGaussianFullGridDensity a (finiteGridElapsed t) y * Gs ℓ y) := by
      congr 1
      apply Finset.sum_congr rfl
      intro ℓ _
      exact (hsi ℓ).2.2 (gs ℓ) (hgs ℓ) ⟨C, fun z => hC _⟩
    _ = _ := by
      congr 1
      rw [← integral_finsetSum _ (fun ℓ _ => hGsi ℓ)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [← Finset.mul_sum, finiteGridFactorialSum_eq_sum_slices]

/-- Factorial-count expectation depends only on the observed finite marginal. -/
theorem lintegral_factorialCount_eq_marginals (P : ConfigurationLaw) (J : Finset ℝ)
    (r : ℕ) (A : Set (Fin r → J × ℝ)) (hA : MeasurableSet A) :
    (∫⁻ x, factorialCount J x r A ∂P) =
      ∫⁻ w, jointFactorialCountingMeasure J r w A ∂marginals J P := by
  rw [marginals, lintegral_map (measurable_jointFactorialCountingMeasure_apply J r hA)
    (Finset.measurable_restrict J)]
  apply lintegral_congr
  intro x
  rw [jointFactorialCountingMeasure, factorialCountingMeasure_apply J _ r hA]
  exact factorialCount_congr_observations J (fun t => by
    simp only [extendJointConfiguration, dite_eq_left t.property]) r A



theorem SameLawOn.lintegral_factorialCount {S : Set ℝ} {P Q : ConfigurationLaw}
    (h : SameLawOn S P Q) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (r : ℕ) (A : Set (Fin r → J × ℝ)) (hA : MeasurableSet A) :
    (∫⁻ x, factorialCount J x r A ∂P) = ∫⁻ x, factorialCount J x r A ∂Q := by
  rw [lintegral_factorialCount_eq_marginals P J r A hA,
    lintegral_factorialCount_eq_marginals Q J r A hA, h J hJ]



theorem factorialCount_chronologicalGrid_eq_ofReal_sum (J : Finset ℝ) {m n : ℕ}
    (τ : Fin m ≃ J) (y : Fin m → Fin n → ℝ) (r : ℕ) (A : Set (Fin r → J × ℝ)) :
    factorialCount J (finiteGridConfigurationPath J (fun t => y (τ.symm t))) r A =
      ENNReal.ofReal (finiteGridFactorialSum τ (A.indicator (fun _ => (1 : ℝ))) y) := by
  rw [factorialCount_chronologicalGrid_eq_sum, finiteGridFactorialSum,
    ENNReal.ofReal_sum_of_nonneg (fun e _ => by exact Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : (fun i => (τ (e i).1, y (e i).1 (e i).2)) ∈ A <;> simp [he]

end InfiniteDyson
