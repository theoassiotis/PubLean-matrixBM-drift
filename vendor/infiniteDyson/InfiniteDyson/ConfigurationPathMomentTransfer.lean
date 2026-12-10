module

public import InfiniteDyson.FiniteDysonContinuousVersion
public import InfiniteDyson.FiniteLinearStatisticMoment





@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal BigOperators Topology Classical CompactlySupported
namespace InfiniteDyson

/-- The configuration cylinder with its zero-time observations fixed at ξ. -/
def configurationGridWithInitial {m : ℕ} (ξ : Configuration) (t : Fin m → Time)
    (x : ℝ → Configuration) (k : Fin m) : Configuration :=
  if t k = 0 then ξ else x (t k)

theorem measurable_configurationGridWithInitial {m : ℕ}
    (ξ : Configuration) (t : Fin m → Time) : Measurable (configurationGridWithInitial ξ t) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : t k = 0
  · simpa only [configurationGridWithInitial, hk, ite_true] using
      (measurable_const : Measurable (fun _ : ℝ → Configuration => ξ))
  · simpa only [configurationGridWithInitial, hk, ite_false] using measurable_pi_apply (t k : ℝ)

/-- Every finite cylinder of the actual continuous path has exactly the law
of the prescribed-initial cylinder. Repeated times and zero times are allowed. -/
theorem ContinuousVersion.map_grid_eq_initial
    {P : ConfigurationLaw} {Q : ConfigurationPathLaw} {ξ : Configuration}
    (hQ : ContinuousVersion P Q ξ) {m : ℕ} (t : Fin m → Time) :
    Q.map (fun y : ConfigurationPath => fun k => y (t k)) =
      P.map (configurationGridWithInitial ξ t) := by
  let τ : Fin m → ℝ := fun k => if t k = 0 then 1 else (t k : ℝ)
  let J : Finset ℝ := Finset.univ.image τ
  let e : Fin m → J := fun k => ⟨τ k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
  let H : (J → Configuration) → Fin m → Configuration :=
    fun y k => if t k = 0 then ξ else y (e k)
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro k
    by_cases hk : t k = 0
    · simpa only [H, hk, ite_true] using (measurable_const : Measurable (fun _ : J → Configuration => ξ))
    · simpa only [H, hk, ite_false] using measurable_pi_apply (e k)
  have hJ : (↑J : Set ℝ) ⊆ Ioi 0 := by
    intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    by_cases hk : t k = 0
    · simp [τ, hk]
    · change 0 < τ k
      simp only [τ, hk, ite_false]
      exact_mod_cast (show 0 < t k from pos_iff_ne_zero.mpr hk)
  have hres : Measurable (fun x : ℝ → Configuration => fun s : J => x s) :=
    Measurable.of_eval fun s => measurable_pi_apply (s : ℝ)
  have hreal : Measurable (fun y : ConfigurationPath => fun s : ℝ => y s.toNNReal) :=
    Measurable.of_eval fun s => ContinuousMap.measurable_eval s.toNNReal
  calc
    _ = (marginals J (Q.map (fun y : ConfigurationPath => fun s : ℝ => y s.toNNReal))).map H := by
      rw [marginals, Measure.map_map hH hres, Measure.map_map (hH.comp hres) hreal]
      apply Measure.map_congr
      filter_upwards [hQ.2.1] with y hy
      funext k
      by_cases hk : t k = 0
      · simpa only [Function.comp_def, H, hk, ite_true, hk] using hy
      · simp only [Function.comp_def, H, hk, ite_false, e, τ, Real.toNNReal_coe]
    _ = (marginals J P).map H := congrArg (fun μ => μ.map H) (hQ.2.2 J hJ)
    _ = _ := by
      rw [marginals, Measure.map_map hH hres]
      congr 1
      funext x k
      by_cases hk : t k = 0 <;>
        simp only [Function.comp_def, H, configurationGridWithInitial, hk, ite_true, ite_false, e, τ]

/-- Finite-dimensional law statement for actual path evaluations, including zero. -/
theorem ContinuousVersion.hasLaw_grid_with_initial
    {P : ConfigurationLaw} {Q : ConfigurationPathLaw} {ξ : Configuration}
    (hQ : ContinuousVersion P Q ξ) {m : ℕ} (t : Fin m → Time) :
    HasLaw (fun y : ConfigurationPath => fun k => y (t k))
      (P.map (configurationGridWithInitial ξ t)) Q :=
  ⟨(Measurable.of_eval fun k => ContinuousMap.measurable_eval (t k)).aemeasurable,
    hQ.map_grid_eq_initial t⟩

/-- Exact real cylinder integrals, without a boundedness or integrability
premise; finiteness can be transferred separately by the following iff. -/
theorem ContinuousVersion.integral_grid_with_initial
    {P : ConfigurationLaw} {Q : ConfigurationPathLaw} {ξ : Configuration}
    (hQ : ContinuousVersion P Q ξ) {m : ℕ} (t : Fin m → Time)
    (G : (Fin m → Configuration) → ℝ) (hG : Measurable G) :
    (∫ y, G (fun k => y (t k)) ∂Q) =
      ∫ x, G (configurationGridWithInitial ξ t x) ∂P := by
  exact ((hQ.hasLaw_grid_with_initial t).integral_comp hG.aestronglyMeasurable).trans
    (integral_map (measurable_configurationGridWithInitial ξ t).aemeasurable hG.aestronglyMeasurable)

/-- Nonnegative cylinder integrals transfer with their exact extended values. -/
theorem ContinuousVersion.lintegral_grid_with_initial
    {P : ConfigurationLaw} {Q : ConfigurationPathLaw} {ξ : Configuration}
    (hQ : ContinuousVersion P Q ξ) {m : ℕ} (t : Fin m → Time)
    (G : (Fin m → Configuration) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ y, G (fun k => y (t k)) ∂Q) =
      ∫⁻ x, G (configurationGridWithInitial ξ t x) ∂P := by
  exact ((hQ.hasLaw_grid_with_initial t).lintegral_comp hG.aemeasurable).trans
    (lintegral_map hG (measurable_configurationGridWithInitial ξ t))

/-- Genuine integrability is equivalent under the cylinder law transfer. -/
theorem ContinuousVersion.integrable_grid_with_initial_iff
    {P : ConfigurationLaw} {Q : ConfigurationPathLaw} {ξ : Configuration}
    (hQ : ContinuousVersion P Q ξ) {m : ℕ} (t : Fin m → Time)
    (G : (Fin m → Configuration) → ℝ) (hG : Measurable G) :
    Integrable (fun y => G (fun k => y (t k))) Q ↔
      Integrable (fun x => G (configurationGridWithInitial ξ t x)) P := by
  have hactual : Measurable (fun y : ConfigurationPath => fun k => y (t k)) :=
    Measurable.of_eval fun k => ContinuousMap.measurable_eval (t k)
  have h1 := integrable_map_measure (μ := Q) hG.aestronglyMeasurable hactual.aemeasurable
  rw [hQ.map_grid_eq_initial t] at h1
  exact h1.symm.trans (integrable_map_measure hG.aestronglyMeasurable
    (measurable_configurationGridWithInitial ξ t).aemeasurable)

private def statisticIncrementPower (φ : C_c(ℝ, ℝ)) (q : ℕ)
    (y : Fin 2 → Configuration) : ℝ := |vagueTest φ (y 1) - vagueTest φ (y 0)| ^ q

private theorem measurable_statisticIncrementPower (φ : C_c(ℝ, ℝ)) (q : ℕ) :
    Measurable (statisticIncrementPower φ q) := by
  have h1 : Measurable (fun y : Fin 2 → Configuration => vagueTest φ (y 1)) :=
    (continuous_vagueTest φ).measurable.comp (measurable_pi_apply (1 : Fin 2))
  have h0 : Measurable (fun y : Fin 2 → Configuration => vagueTest φ (y 0)) :=
    (continuous_vagueTest φ).measurable.comp (measurable_pi_apply (0 : Fin 2))
  unfold statisticIncrementPower
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((h1.sub h0).norm.pow_const q)

/-- Exact absolute increment moments of the actual continuous configuration
paths, including s=0, t=0, and repeated observation times. -/
theorem ContinuousVersion.integral_statistic_increment_abs_pow
    {P : ConfigurationLaw} {Q : ConfigurationPathLaw} {ξ : Configuration}
    (hQ : ContinuousVersion P Q ξ) (φ : C_c(ℝ, ℝ)) (s t : Time) (q : ℕ) :
    (∫ y, |vagueTest φ (y t) - vagueTest φ (y s)| ^ q ∂Q) =
      ∫ x, |finiteSourceStatistic ξ φ t x - finiteSourceStatistic ξ φ s x| ^ q ∂P := by
  have h := hQ.integral_grid_with_initial ![s,t] (statisticIncrementPower φ q)
    (measurable_statisticIncrementPower φ q)
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;>
    simpa only [statisticIncrementPower, Matrix.cons_val_zero, Matrix.cons_val_one,
      configurationGridWithInitial, finiteSourceStatistic, hs, ht, ite_true, ite_false] using h

/-- Extended-valued absolute moments transfer, so finite cylinder moments
are finite genuine moments of the continuous version. -/
theorem ContinuousVersion.lintegral_statistic_increment_abs_pow
    {P : ConfigurationLaw} {Q : ConfigurationPathLaw} {ξ : Configuration}
    (hQ : ContinuousVersion P Q ξ) (φ : C_c(ℝ, ℝ)) (s t : Time) (q : ℕ) :
    (∫⁻ y, ENNReal.ofReal (|vagueTest φ (y t) - vagueTest φ (y s)| ^ q) ∂Q) =
      ∫⁻ x, ENNReal.ofReal (|finiteSourceStatistic ξ φ t x - finiteSourceStatistic ξ φ s x| ^ q) ∂P := by
  have h := hQ.lintegral_grid_with_initial ![s,t]
    (fun y => ENNReal.ofReal (statisticIncrementPower φ q y))
    (measurable_statisticIncrementPower φ q).ennreal_ofReal
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;>
    simpa only [statisticIncrementPower, Matrix.cons_val_zero, Matrix.cons_val_one,
      configurationGridWithInitial, finiteSourceStatistic, hs, ht, ite_true, ite_false] using h

/-- Integrability of every absolute increment power transfers in both directions. -/
theorem ContinuousVersion.integrable_statistic_increment_abs_pow_iff
    {P : ConfigurationLaw} {Q : ConfigurationPathLaw} {ξ : Configuration}
    (hQ : ContinuousVersion P Q ξ) (φ : C_c(ℝ, ℝ)) (s t : Time) (q : ℕ) :
    Integrable (fun y => |vagueTest φ (y t) - vagueTest φ (y s)| ^ q) Q ↔
      Integrable (fun x => |finiteSourceStatistic ξ φ t x - finiteSourceStatistic ξ φ s x| ^ q) P := by
  have h := hQ.integrable_grid_with_initial_iff ![s,t] (statisticIncrementPower φ q)
    (measurable_statisticIncrementPower φ q)
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;>
    simpa only [statisticIncrementPower, Matrix.cons_val_zero, Matrix.cons_val_one,
      configurationGridWithInitial, finiteSourceStatistic, hs, ht, ite_true, ite_false] using h

/-- Each compact linear statistic of an actual configuration path is continuous. -/
theorem continuous_configurationPath_statistic (φ : C_c(ℝ, ℝ)) (y : ConfigurationPath) :
    Continuous (fun t : Time => vagueTest φ (y t)) :=
  (continuous_vagueTest φ).comp y.continuous

end InfiniteDyson
