module

public import InfiniteDyson.DeterminantalGenerating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic




@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped Classical ENNReal BigOperators

namespace InfiniteDyson

noncomputable section

def pairDiagonal (J : Finset ℝ) : Set (Fin 2 → J × ℝ) := {u | u 0 = u 1}

theorem measurableSet_pairDiagonal (J : Finset ℝ) : MeasurableSet (pairDiagonal J) :=
  measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)

theorem correlationDet_pairDiagonal_eq_zero (K : CorrelationKernel) (J : Finset ℝ)
    (u : Fin 2 → J × ℝ) (hu : u ∈ pairDiagonal J) : correlationDet K J 2 u = 0 := by
  change u 0 = u 1 at hu
  simp [correlationDet, Matrix.det_fin_two, hu]



theorem simple_of_factorialCount_pairDiagonal_eq_zero (J : Finset ℝ) (x : ℝ → Configuration)
    (hzero : factorialCount J x 2 (pairDiagonal J) = 0) :
    ∀ t : J, (x t).Simple := by
  intro t y
  by_contra hbad
  have hbig : (1 : ℝ≥0∞) < (x t).mass {y} := lt_of_not_ge hbad
  obtain ⟨m, hm⟩ := (x t).naturalMass {y} (measurableSet_singleton y) Bornology.isBounded_singleton
  have hmge : 2 ≤ m := by rw [hm] at hbig; exact_mod_cast hbig
  let e : Fin 2 ↪ SpaceTimeAtoms J x :=
    ⟨fun i => ⟨((t, y), i.val), by
      rw [hm]
      exact_mod_cast (i.isLt.trans_le hmge)⟩,
      fun i j hij => Fin.ext (congrArg (fun a : SpaceTimeAtoms J x => a.val.2) hij)⟩
  have he : (fun i => (e i).val.1) ∈ pairDiagonal J := rfl
  have hle := ENNReal.le_tsum (f := fun a : Fin 2 ↪ SpaceTimeAtoms J x =>
    if (fun i => (a i).val.1) ∈ pairDiagonal J then (1 : ℝ≥0∞) else 0) e
  have hone : (1 : ℝ≥0∞) ≤ factorialCount J x 2 (pairDiagonal J) := by
    simpa only [he, ite_true, factorialCount] using hle
  rw [hzero] at hone
  exact not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 1) hone

/-- One probability-one event gives simplicity at every time in a fixed finite
observation set, simultaneously for all spatial points. -/
theorem Determinantal.ae_simple_finite {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S) :
    ∀ᵐ x ∂P, ∀ t : J, (x t).Simple := by
  have hc := ((h.2.2 J hJ 2).2 (pairDiagonal J) (measurableSet_pairDiagonal J))
  have hi : (∫⁻ x, factorialCount J x 2 (pairDiagonal J) ∂P) = 0 := by
    rw [hc.2]
    apply setLIntegral_eq_zero (measurableSet_pairDiagonal J)
    intro u hu
    simp [correlationDet_pairDiagonal_eq_zero K J u hu]
  have hz := (lintegral_eq_zero_iff' hc.1).mp hi
  exact hz.mono fun x hx => simple_of_factorialCount_pairDiagonal_eq_zero J x hx

theorem Determinantal.ae_simple_at {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S) : ∀ᵐ x ∂P, (x t).Simple := by
  filter_upwards [h.ae_simple_finite {t} (by simpa using ht)] with x hx
  exact hx ⟨t, by simp⟩

/-- Same-kernel laws have the same void probability in every finite mixed-time
collection of bounded Borel windows. -/
theorem Determinantal.mixed_window_void_probability_eq {S : Set ℝ} {P Q : ConfigurationLaw}
    {K : CorrelationKernel} (hP : Determinantal S P K) (hQ : Determinantal S Q K)
    (J : Finset ℝ) (hJ : ↑J ⊆ S) (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t)) :
    P {x | ∀ t : J, (x t).mass (W t) = 0} = Q {x | ∀ t : J, (x t).mass (W t) = 0} := by
  have h := congrArg (fun μ : Measure ℕ => μ {0}) (hP.windowCount_law_eq hQ J hJ W hW hWb)
  rw [Measure.map_apply (measurable_spaceTimeWindowCount W hW) (measurableSet_singleton 0),
    Measure.map_apply (measurable_spaceTimeWindowCount W hW) (measurableSet_singleton 0)] at h
  have he (x : ℝ → Configuration) : spaceTimeWindowCount W x = 0 ↔
      ∀ t : J, (x t).mass (W t) = 0 := by
    simp_rw [fun t : J => (x t).measure_eq_count (hW t) (hWb t)]
    simp [spaceTimeWindowCount, Finset.sum_eq_zero_iff]
  have hSet : (spaceTimeWindowCount W) ⁻¹' ({0} : Set ℕ) =
      {x | ∀ t : J, (x t).mass (W t) = 0} := by
    ext x
    exact he x
  rw [hSet] at h
  exact h

end
end InfiniteDyson
