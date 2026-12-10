module

public import MatrixBMDrift.Section5DensityLimit
public import MatrixBMDrift.UnitaryBesselConfluenceDouble
public import MatrixBMDrift.BesqVandermondeOrigin
public import MatrixBMDrift.BesqFellerConditioning

/-! Literal zero-start confluence and the probability limit in Lemma 5.9. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open MatrixBMDrift.CompactHaarSchur

namespace MatrixBMDrift

/-- The strict positive chamber approaches the coincident origin at
every finite width. -/
theorem positiveChamber_nhdsWithin_zero_neBot (n : ℕ) :
    NeBot (𝓝[positiveChamber n] (0 : Row n)) := by
  have h : Tendsto (strictRowApproximation (0 : Row n)) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝[positiveChamber n] (0 : Row n)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_strictRowApproximation _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ⟨strictRowApproximation_pos _ (fun _ => le_rfl) hε,
      strictRowApproximation_strictMono _ monotone_const hε⟩
  exact h.neBot

theorem tendsto_centralSpectralDensity_from_positive {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (t : Time) (z y : Row n) :
    Tendsto (fun x => centralSpectralDensity ν t x y) (𝓝[positiveChamber n] z)
      (𝓝 (centralSpectralDensity ν t z y)) := by
  have hEq (x : Row n) : centralSpectralDensity ν t x y =
      crossBlockVandermonde y * singleAlternant (fun j a => besqDensity ν t a (y j)) x := by
    simp only [centralSpectralDensity, singleAlternant, mul_div_assoc]
  simp only [hEq]
  apply Tendsto.const_mul _
  apply (tendsto_singleAlternant_of_strict z (fun j a => besqDensity ν t a (y j)) ?_).mono_left
    (nhdsWithin_mono _ (fun _ hz => hz.2))
  intro i j
  exact (contDiff_besqDensity_start hν t (y j)).contDiffAt.of_le (by exact_mod_cast le_top)

/-- The literal confluent BESQ density is the limit along all strict
positive starts, including when the smallest drift rate vanishes. -/
theorem tendsto_driftSpectralDensity_zero_from_positive {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (y : Row n) :
    Tendsto (fun x => driftSpectralDensity ν μ.val t x y) (𝓝[positiveChamber n] (0 : Row n))
      (𝓝 (driftSpectralDensity ν μ.val t 0 y)) := by
  have hB := (tendsto_doubleAlternant_besselSeries_right_of_strict hν μ.val
    (0 : Row n) hμ.injective).mono_left (nhdsWithin_mono _ (fun _ hx =>
      (show _ ∈ positiveChamber n from hx).2))
  have hB₀ : doubleAlternant (fun a z => besselSeries ν (a*z)) μ.val (0 : Row n) ≠ 0 := by
    rw [doubleAlternant_besselSeries_zero_right hν]
    exact (Finset.prod_pos fun j _ => doubleBesselZeroCoefficient_pos hν j.val).ne'
  unfold driftSpectralDensity
  apply Tendsto.mul _ (tendsto_centralSpectralDensity_from_positive hν t 0 y)
  exact Tendsto.const_mul _ (tendsto_const_nhds.div hB hB₀)

theorem driftSpectralDensity_positive_interior {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (ht : 0 < t)
    {x y : Row n} (hx : x ∈ positiveChamber n) (hy : y ∈ positiveChamber n) :
    0 < driftSpectralDensity ν μ.val t x y := by
  rw [← generalConditionedDensity_besq_eq_driftSpectralDensity hν μ hμ t hx hy]
  unfold generalConditionedDensity
  let rate : Row n := fun i => μ.val i / 2
  have hOrder : StrictMono rate := hμ.div_const (by norm_num)
  have hRate (i : Fin n) : 0 ≤ rate i := div_nonneg (μ.property.1 i) (by norm_num)
  have hX := determinantH_besselPhi_pos hν rate x hOrder hx.2 hRate hx.1
  have hY := determinantH_besselPhi_pos hν rate y hOrder hy.2 hRate hy.1
  exact mul_pos (mul_pos (Real.exp_pos _) (div_pos hY hX))
    (det_besqDensity_pos hν t ht x y hx.2 hy.2 hx.1 hy.1)

/-- The paper's candidate zero-entrance measure, with the literal
confluent density relative to the ordered volume. -/
def wideBesqZeroEntranceMeasure {n : ℕ} (ν : ℝ) (μ : ClosedChamber n) (t : Time) :
    Measure (Row n) :=
  densityOn volume (positiveChamber n) (driftSpectralDensity ν μ.val t 0)

theorem wideBesqZeroEntranceMeasure_hasDensity {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν μ.val))
    (t : Time) (ht : 0 < t) :
    HasDensityOn (wideBesqZeroEntranceMeasure ν μ t) volume (positiveChamber n)
      (driftSpectralDensity ν μ.val t 0) := by
  classical
  let C := positiveChamber n
  let l := 𝓝[C] (0 : Row n)
  let : NeBot l := positiveChamber_nhdsWithin_zero_neBot n
  have hPos := ae_restrict_mem (μ := (volume : Measure (Row n))) (measurableSet_positiveChamber n)
  have hLim : ∀ᵐ y ∂(volume : Measure (Row n)).restrict C,
      Tendsto (fun x => driftSpectralDensity ν μ.val t x y) l
        (𝓝 (driftSpectralDensity ν μ.val t 0 y)) :=
    ae_of_all _ fun y => tendsto_driftSpectralDensity_zero_from_positive hν μ hμ t y
  refine ⟨?_, ?_, rfl⟩
  · let f (x : Row n) := if x ∈ C then driftSpectralDensity ν μ.val t x else fun _ => 0
    have hf (x) : AEMeasurable (f x) ((volume : Measure (Row n)).restrict C) := by
      by_cases hx : x ∈ C
      · simpa only [f, ite_eq_left hx] using (hQ x hx t ht).1
      · simpa only [f, ite_eq_right hx] using
          (aemeasurable_const : AEMeasurable (fun _ : Row n => (0 : ℝ)) _)
    apply aemeasurable_of_tendsto_metrizable_ae l hf
    filter_upwards [hLim] with y hy
    apply hy.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : Row n)) (s := C)] with x hx
    simp only [f, ite_eq_left hx]
  · filter_upwards [hPos,hLim] with y hy h
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin (a := (0 : Row n)) (s := C)] with x hx
    exact (driftSpectralDensity_positive_interior hν μ hμ t ht hx hy).le

/-- Lemma 5.9 reduced to the mass of its explicit zero-start density.
The exact confluent limit passes through every measurable kernel test. -/
theorem wideBesq_zero_entrance_of_mass {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν μ.val))
    (hMass : ∀ t : Time, 0 < t → IsProbabilityMeasure (wideBesqZeroEntranceMeasure ν μ t)) :
    IsStrictChamberEntranceLaw (wideBesqZeroEntranceMeasure ν μ) Q := by
  let : NeBot (𝓝[positiveChamber n] (0 : Row n)) := positiveChamber_nhdsWithin_zero_neBot n
  exact strictChamberEntrance_of_density_limit 0 Q (driftSpectralDensity ν μ.val) hQ
    (wideBesqZeroEntranceMeasure ν μ) (fun t => driftSpectralDensity ν μ.val t 0) hMass
    (wideBesqZeroEntranceMeasure_hasDensity hν μ hμ Q hQ)
    (fun t _ => ae_of_all _ fun y => tendsto_driftSpectralDensity_zero_from_positive hν μ hμ t y)

end MatrixBMDrift
