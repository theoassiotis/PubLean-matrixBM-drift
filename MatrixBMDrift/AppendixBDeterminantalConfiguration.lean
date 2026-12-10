module

public import MatrixBMDrift.AppendixBDeterminantalTransition
public import MatrixBMDrift.AppendixBDeterminantalFactorial



@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory InfiniteDyson
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- Mark all spatial coordinates by the actual singleton observation time. -/
def singletonMark (t : ℝ) {k : ℕ} (y : Fin k → ℝ) : Fin k → ({t} : Finset ℝ) × ℝ :=
  fun i => (default, y i)

theorem measurable_singletonMark (t : ℝ) (k : ℕ) : Measurable (@singletonMark t k) :=
  measurable_pi_iff.mpr (fun i => measurable_const.prodMk (measurable_pi_apply i))

/-- The point-process law of the actual row, on the pinned configuration carrier. -/
def singleRowConfigurationLaw {n : ℕ} (Q : Measure (Row n)) (t : ℝ) : ConfigurationLaw :=
  Q.map (fun y => finiteGridConfigurationPath ({t} : Finset ℝ) (fun _ => y))



theorem expectedFactorialMeasure_singleRow {n : ℕ} (Q : Measure (Row n)) (t : ℝ) (k : ℕ) :
    expectedFactorialMeasure (singleRowConfigurationLaw Q t) ({t} : Finset ℝ) k =
      (rowFactorialMeasure Q k).map (singletonMark t) := by
  classical
  let J : Finset ℝ := {t}
  let E₀ : J × Fin n ≃ Fin n :=
    { toFun := Prod.snd
      invFun := fun i => (default, i)
      left_inv := fun p => by ext <;> simp [Subsingleton.elim p.1 default]
      right_inv := fun i => rfl }
  let E : (Fin k ↪ J × Fin n) ≃ (Fin k ↪ Fin n) := (Equiv.refl (Fin k)).embeddingCongr E₀
  have ho (e : Fin k ↪ J × Fin n) : Measurable
      (fun y : Row n => fun i => ((e i).1, y (e i).2)) :=
    measurable_pi_iff.mpr (fun i => measurable_const.prodMk (measurable_pi_apply _))
  have hs (e : Fin k ↪ Fin n) : Measurable (fun y : Row n => y ∘ e) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  ext A hA
  rw [expectedFactorialMeasure_apply _ _ _ hA]
  unfold singleRowConfigurationLaw
  have hc : Measurable (fun y : Row n => finiteGridConfigurationPath ({t} : Finset ℝ) (fun _ => y)) :=
    (measurable_finiteGridConfigurationPath ({t} : Finset ℝ) n).comp
      (measurable_pi_iff.mpr (fun _ => measurable_id))
  rw [lintegral_map (measurable_factorialCount _ _ hA) hc]
  simp_rw [factorialCount_finiteGrid_eq_sum]
  have hm (e : Fin k ↪ J × Fin n) : Measurable
      (fun y : Row n => if (fun i => ((e i).1, y (e i).2)) ∈ A then (1 : ℝ≥0∞) else 0) := by
    exact Measurable.ite (hA.preimage (ho e)) measurable_const measurable_const
  rw [lintegral_finsetSum _ (fun e _ => hm e)]
  rw [Measure.map_apply (measurable_singletonMark t k) hA]
  unfold rowFactorialMeasure
  rw [Measure.finsetSum_apply]
  simp_rw [Measure.map_apply (hs _) (hA.preimage (measurable_singletonMark t k))]
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  have heq : (fun y : Row n => singletonMark t (y ∘ E e)) =
      (fun y : Row n => fun i => ((e i).1, y (e i).2)) := by
    funext y i
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl
  change (∫⁻ y, if (fun i => ((e i).1, y (e i).2)) ∈ A then 1 else 0 ∂Q) =
    Q ((fun y : Row n => singletonMark t (y ∘ E e)) ⁻¹' A)
  rw [heq]
  exact lintegral_indicator_one (hA.preimage (ho e))




theorem expectedFactorialMeasure_conditionedTransition {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (hx : ∀ i, x i ∈ D.interval) (hH : determinantH D.eigenfunction rate x ≠ 0)
    (t : Time) (ht : 0<t) (hp : Measurable (Function.uncurry (D.p t)))
    (Q : Measure (Row n))
    (hQ : HasDensityOn Q volume (orderedIn D.interval n)
      (generalConditionedDensity D.eigenfunction D.p rate t x)) (k : ℕ) :
    expectedFactorialMeasure (singleRowConfigurationLaw Q (t : ℝ)) ({(t : ℝ)} : Finset ℝ) k =
      ((Measure.pi (fun _ : Fin k => volume.restrict D.interval)).withDensity
        (fun y => ENNReal.ofReal
          (kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y))).map
            (singletonMark (t : ℝ)) := by
  rw [expectedFactorialMeasure_singleRow,
    rowFactorialMeasure_conditionedTransition_all D rate x hD hr hx hH t ht hp Q hQ]

end MatrixBMDrift.AppendixB
