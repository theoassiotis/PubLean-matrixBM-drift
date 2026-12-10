module

public import MatrixBMDrift.Section4StrongRow
public import MatrixBMDrift.BesqSection4Unequal
public import MatrixBMDrift.YamadaWatanabeCompatibility
public import MatrixBMDrift.WideBesselCoefficients
import Mathlib.Tactic

/-! Actual strong adjacent BESQ rows on a supplied driver basis. Equal
steps use moving lower walls in place of a false dual left Feller test. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration Time mΩ}

/-- The even/equal step is constructed with its literal dual drift.
Its lower moving wall at every coordinate excludes the scalar exit at zero. -/
theorem exists_strongWideBesqEqualRow
    {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    {B : Fin (n+1) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (Y : Time → Ω → Row (n+1)) (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, Y t ω ∈ positiveChamber (n+1))
    (ξ : Ω → Row (n+1)) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, ξ ω ∈ positiveChamber (n+1) ∧
      InterlacingDiffusions.equalInterlaces (ξ ω) (Y 0 ω)) :
    Nonempty (Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (wideBesqDualDrift ν θ) (Ioi 0) (InterlacingWallIndices.equal (n+1)) ξ Y) := by
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := (yamadaWatanabe_wideBessel hν hθ).2.pinnedCompatibility
  have hLower : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioi (0 : ℝ) :=
    hY.mono fun _ h => ⟨h.1,fun t => ⟨(h.2 t).2,(h.2 t).1⟩⟩
  have hStart : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ Ioi (0 : ℝ)) ∧
      (∀ i r, (InterlacingWallIndices.equal (n+1)).lower i=some r → Y 0 ω r ≤ ξ ω i) ∧
      (∀ i r, (InterlacingWallIndices.equal (n+1)).upper i=some r → ξ ω i ≤ Y 0 ω r) :=
    hInit.mono fun ω h => ⟨h.1.1,InterlacingWallIndices.equal_weak_incidence h.2⟩
  exact exists_section4StrongRow_of_regular (wideBesqDual_regularOn hν hθ) zero_lt_one
    hNull hYA hLower hξ hStart hρ L 2 hLip (fun x hx y hy _ => hNoise x hx y hy)
    (by norm_num : (0 : ℝ) < 1/2) zero_lt_one (wideBesqDual_upper_nonarrival hν hθ)
    (Or.inr fun i => ⟨i,InterlacingWallIndices.equal_lower i⟩)

/-- The odd/unequal step is constructed with the literal primal drift.
Both scalar endpoints have their actual proved nonarrival tests. -/
theorem exists_strongWideBesqUnequalRow
    {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    {B : Fin (n+2) → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (Y : Time → Ω → Row (n+1)) (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, Y t ω ∈ positiveChamber (n+1))
    (ξ : Ω → Row (n+2)) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, ξ ω ∈ positiveChamber (n+2) ∧
      InterlacingDiffusions.unequalInterlaces (ξ ω) (Y 0 ω)) :
    Nonempty (Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ))
      (Ioi 0) (InterlacingWallIndices.unequal (n+1)) ξ Y) := by
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := (yamadaWatanabe_wideBessel hν hθ).1.pinnedCompatibility
  have hLower : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioi (0 : ℝ) :=
    hY.mono fun _ h => ⟨h.1,fun t => ⟨(h.2 t).2,(h.2 t).1⟩⟩
  have hStart : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ Ioi (0 : ℝ)) ∧
      (∀ i r, (InterlacingWallIndices.unequal (n+1)).lower i=some r → Y 0 ω r ≤ ξ ω i) ∧
      (∀ i r, (InterlacingWallIndices.unequal (n+1)).upper i=some r → ξ ω i ≤ Y 0 ω r) :=
    hInit.mono fun ω h => ⟨h.1.1,InterlacingWallIndices.unequal_weak_incidence h.2⟩
  exact exists_section4StrongRow_of_regular (wideBesq_regularOn hν hθ) zero_lt_one
    hNull hYA hLower hξ hStart hρ L 2 hLip (fun x hx y hy _ => hNoise x hx y hy)
    zero_lt_one zero_lt_one (wideBesqUnequal_upperSigma hν hθ)
    (Or.inl (wideBesqUnequal_lowerSigma hν hθ))

end MatrixBMDrift
