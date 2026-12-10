module

public import InfiniteDyson.FactorialExpectedMeasure
public import InfiniteDyson.FiniteConfigurationConvergence








@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal Classical
namespace InfiniteDyson

private theorem ofTuple_singleton_mass_eq_fibre_card {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    (Configuration.ofTuple x).mass {r} = (Fintype.card {i : Fin n // x i = r} : ℝ≥0∞) := by
  rw [Configuration.ofTuple_mass_eq_card x (measurableSet_singleton r)]
  simp only [Fintype.card_subtype, Set.mem_singleton_iff]



def tupleLabelledFibreEquivFin {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    {a : (Configuration.ofTuple x).LabelledAtoms // a.val.1 = r} ≃
      Fin (Fintype.card {i : Fin n // x i = r}) where
  toFun a := ⟨a.val.val.2, by
    have h := a.val.property
    rw [a.property, ofTuple_singleton_mass_eq_fibre_card] at h
    exact_mod_cast h⟩
  invFun k := ⟨⟨(r, k.val), by
    rw [ofTuple_singleton_mass_eq_fibre_card]
    exact_mod_cast k.isLt⟩, rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact a.property.symm
    · rfl
  right_inv k := rfl

 
def tupleLabelledAtomsEquiv {n : ℕ} (x : Fin n → ℝ) :
    Fin n ≃ (Configuration.ofTuple x).LabelledAtoms :=
  Equiv.ofFiberEquiv (fun r => (Fintype.equivFin {i : Fin n // x i = r}).trans
    (tupleLabelledFibreEquivFin x r).symm)

theorem tupleLabelledAtomsEquiv_position {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (tupleLabelledAtomsEquiv x i).val.1 = x i := by
  exact Equiv.ofFiberEquiv_map (fun r =>
    (Fintype.equivFin {j : Fin n // x j = r}).trans (tupleLabelledFibreEquivFin x r).symm) i

/-- The finite grid path uses the actual finite configuration at each observed time. -/
def finiteGridConfigurationPath (J : Finset ℝ) {n : ℕ} (y : J → Fin n → ℝ) :
    ℝ → Configuration := extendJointConfiguration J (fun t => Configuration.ofTuple (y t))

@[simp] theorem finiteGridConfigurationPath_at (J : Finset ℝ) {n : ℕ}
    (y : J → Fin n → ℝ) (t : J) : finiteGridConfigurationPath J y t = Configuration.ofTuple (y t) := by
  simp only [finiteGridConfigurationPath, extendJointConfiguration, dite_eq_left t.property]

 
def finiteGridAtomsEquiv (J : Finset ℝ) {n : ℕ} (y : J → Fin n → ℝ) :
    (J × Fin n) ≃ SpaceTimeAtoms J (finiteGridConfigurationPath J y) where
  toFun p :=
    let a := tupleLabelledAtomsEquiv (y p.1) p.2
    ⟨((p.1, a.val.1), a.val.2), by
      simpa only [finiteGridConfigurationPath_at] using a.property⟩
  invFun a :=
    (a.val.1.1, (tupleLabelledAtomsEquiv (y a.val.1.1)).symm
      ⟨(a.val.1.2, a.val.2), by
        simpa only [finiteGridConfigurationPath_at] using a.property⟩)
  left_inv p := by
    rcases p with ⟨t, i⟩
    change (t, (tupleLabelledAtomsEquiv (y t)).symm (tupleLabelledAtomsEquiv (y t) i)) = (t, i)
    rw [Equiv.symm_apply_apply]
  right_inv a := by
    have h := (tupleLabelledAtomsEquiv (y a.val.1.1)).apply_symm_apply
      (⟨(a.val.1.2, a.val.2), by simpa only [finiteGridConfigurationPath_at] using a.property⟩ :
        (Configuration.ofTuple (y a.val.1.1)).LabelledAtoms)
    apply Subtype.ext
    change ((a.val.1.1, _), _) = a.val
    have hpos := congrArg (fun b : (Configuration.ofTuple (y a.val.1.1)).LabelledAtoms => b.val.1) h
    have hmult := congrArg (fun b : (Configuration.ofTuple (y a.val.1.1)).LabelledAtoms => b.val.2) h
    exact Prod.ext (Prod.ext rfl hpos) hmult

theorem finiteGridAtomsEquiv_visible (J : Finset ℝ) {n : ℕ}
    (y : J → Fin n → ℝ) (p : J × Fin n) :
    (finiteGridAtomsEquiv J y p).val.1 = (p.1, y p.1 p.2) := by
  exact Prod.ext rfl (tupleLabelledAtomsEquiv_position (y p.1) p.2)



theorem factorialCount_finiteGrid_eq_sum (J : Finset ℝ) {n : ℕ}
    (y : J → Fin n → ℝ) (l : ℕ) (A : Set (Fin l → J × ℝ)) :
    factorialCount J (finiteGridConfigurationPath J y) l A =
      ∑ e : Fin l ↪ J × Fin n,
        if (fun i => ((e i).1, y (e i).1 (e i).2)) ∈ A then 1 else 0 := by
  let E := (Equiv.refl (Fin l)).embeddingCongr (finiteGridAtomsEquiv J y)
  unfold factorialCount
  rw [← E.tsum_eq (fun e : Fin l ↪ SpaceTimeAtoms J (finiteGridConfigurationPath J y) =>
    if (fun i => (e i).val.1) ∈ A then (1 : ℝ≥0∞) else 0), tsum_fintype]
  apply Finset.sum_congr rfl
  intro e _
  have hv : (fun i => ((E e) i).val.1) = fun i => ((e i).1, y (e i).1 (e i).2) := by
    funext i
    exact finiteGridAtomsEquiv_visible J y (e i)
  rw [hv]



theorem factorialCountingMeasure_finiteGrid_eq_sum (J : Finset ℝ) {n : ℕ}
    (y : J → Fin n → ℝ) (l : ℕ) :
    factorialCountingMeasure J (finiteGridConfigurationPath J y) l =
      ∑ e : Fin l ↪ J × Fin n, Measure.dirac (fun i => ((e i).1, y (e i).1 (e i).2)) := by
  apply Measure.ext
  intro A hA
  rw [factorialCountingMeasure_apply J _ l hA, factorialCount_finiteGrid_eq_sum,
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]

 
theorem jointFactorialCountingMeasure_ofTuple_eq_sum (J : Finset ℝ) {n : ℕ}
    (y : J → Fin n → ℝ) (l : ℕ) :
    jointFactorialCountingMeasure J l (fun t => Configuration.ofTuple (y t)) =
      ∑ e : Fin l ↪ J × Fin n, Measure.dirac (fun i => ((e i).1, y (e i).1 (e i).2)) :=
  factorialCountingMeasure_finiteGrid_eq_sum J y l



theorem integral_factorialCountingMeasure_finiteGrid {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (J : Finset ℝ) {n : ℕ}
    (y : J → Fin n → ℝ) (l : ℕ) (g : (Fin l → J × ℝ) → V) :
    (∫ u, g u ∂factorialCountingMeasure J (finiteGridConfigurationPath J y) l) =
      ∑ e : Fin l ↪ J × Fin n, g (fun i => ((e i).1, y (e i).1 (e i).2)) := by
  have hi (e : Fin l ↪ J × Fin n) : Integrable g
      (Measure.dirac (fun i => ((e i).1, y (e i).1 (e i).2))) := integrable_dirac (by simp)
  rw [factorialCountingMeasure_finiteGrid_eq_sum]
  calc
    _ = ∑ e : Fin l ↪ J × Fin n,
        ∫ u, g u ∂Measure.dirac (fun i => ((e i).1, y (e i).1 (e i).2)) :=
      integral_finsetSum_measure (fun e _ => hi e)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact integral_dirac _ _



theorem factorialCount_chronologicalGrid_eq_sum (J : Finset ℝ) {m n : ℕ}
    (τ : Fin m ≃ J) (y : Fin m → Fin n → ℝ) (l : ℕ) (A : Set (Fin l → J × ℝ)) :
    factorialCount J (finiteGridConfigurationPath J (fun t => y (τ.symm t))) l A =
      ∑ e : Fin l ↪ Fin m × Fin n,
        if (fun i => (τ (e i).1, y (e i).1 (e i).2)) ∈ A then 1 else 0 := by
  rw [factorialCount_finiteGrid_eq_sum]
  let E := (Equiv.refl (Fin l)).embeddingCongr (Equiv.prodCongr τ (Equiv.refl (Fin n)))
  rw [← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro e _
  have hv : (fun i => ((E e i).1, y (τ.symm (E e i).1) (E e i).2)) =
      fun i => (τ (e i).1, y (e i).1 (e i).2) := by
    funext i
    change (τ (e i).1, y (τ.symm (τ (e i).1)) (e i).2) = _
    rw [Equiv.symm_apply_apply]
  rw [hv]

theorem factorialCountingMeasure_chronologicalGrid_eq_sum (J : Finset ℝ) {m n : ℕ}
    (τ : Fin m ≃ J) (y : Fin m → Fin n → ℝ) (l : ℕ) :
    factorialCountingMeasure J (finiteGridConfigurationPath J (fun t => y (τ.symm t))) l =
      ∑ e : Fin l ↪ Fin m × Fin n, Measure.dirac (fun i => (τ (e i).1, y (e i).1 (e i).2)) := by
  apply Measure.ext
  intro A hA
  rw [factorialCountingMeasure_apply J _ l hA, factorialCount_chronologicalGrid_eq_sum,
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]

theorem integral_factorialCountingMeasure_chronologicalGrid {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (J : Finset ℝ) {m n : ℕ} (τ : Fin m ≃ J) (y : Fin m → Fin n → ℝ)
    (l : ℕ) (g : (Fin l → J × ℝ) → V) :
    (∫ u, g u ∂factorialCountingMeasure J
      (finiteGridConfigurationPath J (fun t => y (τ.symm t))) l) =
      ∑ e : Fin l ↪ Fin m × Fin n, g (fun i => (τ (e i).1, y (e i).1 (e i).2)) := by
  have hi (e : Fin l ↪ Fin m × Fin n) : Integrable g
      (Measure.dirac (fun i => (τ (e i).1, y (e i).1 (e i).2))) := integrable_dirac (by simp)
  rw [factorialCountingMeasure_chronologicalGrid_eq_sum]
  calc
    _ = ∑ e : Fin l ↪ Fin m × Fin n,
        ∫ u, g u ∂Measure.dirac (fun i => (τ (e i).1, y (e i).1 (e i).2)) :=
      integral_finsetSum_measure (fun e _ => hi e)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact integral_dirac _ _

private theorem finiteGrid_pi_count {ι X : Type*} [Fintype ι] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    Measure.pi (fun _ : ι => (Measure.count : Measure X)) = Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]



theorem measurePreserving_spaceTimeReference_split (J : Finset ℝ) (l : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow J ℝ (Fin l))
      (spaceTimeReference J l)
      ((Measure.count : Measure (Fin l → J)).prod (volume : Measure (Fin l → ℝ))) := by
  simpa only [spaceTimeReference, finiteGrid_pi_count, ← volume_pi] using
    measurePreserving_arrowProdEquivProdArrow J ℝ (Fin l)
      (fun _ => (Measure.count : Measure J)) (fun _ => (volume : Measure ℝ))

/-- Exact nonnegative reference integration by fixed observed-time vectors. -/
theorem lintegral_spaceTimeReference_eq_sum_timeVectors (J : Finset ℝ) (l : ℕ)
    (H : (Fin l → J × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ u, H u ∂spaceTimeReference J l) =
      ∑ t : Fin l → J, ∫⁻ z : Fin l → ℝ, H (fun i => (t i, z i)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow J ℝ (Fin l)
  have he := measurePreserving_spaceTimeReference_split J l
  calc
    _ = ∫⁻ p : (Fin l → J) × (Fin l → ℝ), H (e.symm p)
        ∂(Measure.count.prod volume) :=
      ((he.symm e).lintegral_comp_emb e.symm.measurableEmbedding H).symm
    _ = ∫⁻ t : Fin l → J, ∫⁻ z : Fin l → ℝ, H (e.symm (t, z)) ∂volume ∂Measure.count :=
      lintegral_prod _ (hH.comp e.symm.measurable).aemeasurable
    _ = _ := by rw [lintegral_count, tsum_fintype]; rfl

/-- Exact Bochner reference integration by fixed observed-time vectors. -/
theorem integral_spaceTimeReference_eq_sum_timeVectors {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (J : Finset ℝ) (l : ℕ) (H : (Fin l → J × ℝ) → V)
    (hH : Integrable H (spaceTimeReference J l)) :
    (∫ u, H u ∂spaceTimeReference J l) =
      ∑ t : Fin l → J, ∫ z : Fin l → ℝ, H (fun i => (t i, z i)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow J ℝ (Fin l)
  have he := measurePreserving_spaceTimeReference_split J l
  have hi := (he.symm e).integrable_comp_of_integrable hH
  calc
    _ = ∫ p : (Fin l → J) × (Fin l → ℝ), H (e.symm p)
        ∂(Measure.count.prod volume) := ((he.symm e).integral_comp' H).symm
    _ = ∫ t : Fin l → J, ∫ z : Fin l → ℝ, H (e.symm (t, z)) ∂volume ∂Measure.count :=
      integral_prod _ hi
    _ = _ := by rw [integral_count]; rfl

/-- The actual finite grid configuration path is a measurable function of all rows. -/
theorem measurable_finiteGridConfigurationPath (J : Finset ℝ) (n : ℕ) :
    Measurable (finiteGridConfigurationPath J : (J → Fin n → ℝ) → ℝ → Configuration) := by
  exact (measurable_extendJointConfiguration J).comp
    (Measurable.of_eval (fun t => (Configuration.continuous_ofTuple n).measurable.comp
      (measurable_pi_apply t)))

theorem measurable_factorialCountingMeasure_finiteGrid (J : Finset ℝ) (n l : ℕ) :
    Measurable (fun y : J → Fin n → ℝ => factorialCountingMeasure J
      (finiteGridConfigurationPath J y) l) :=
  (measurable_factorialCountingMeasure J l).comp (measurable_finiteGridConfigurationPath J n)

end InfiniteDyson
