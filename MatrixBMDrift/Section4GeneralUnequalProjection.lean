module

public import MatrixBMDrift.Section4GeneralUnequalDensity
public import MatrixBMDrift.Section4AmbientReadout
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! The actual unequal general pair law gives the exact ambient upper
transition density and the evolved Gibbs law of Proposition 4.12. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- Given the actual pair FDD, the supplied rows have precisely the
unequal-width projection and evolved pair law of the paper. -/
theorem generalUnequal_projection_and_history_of_pairLaw
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row n}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν₀ : Measure (interiorStrictChamber (Ioi 0) (n+1))) [IsProbabilityMeasure ν₀]
    (x₀ : interiorStrictChamber (Ioi 0) (n+1))
    (J : MarkovTransitionFamily (GeneralUnequalLive n))
    (hJ : ∀ s t, s ≤ t → J.kernel s t = h.unequalPairKernel (t-s))
    (Z : Time → Ω → GeneralUnequalLive n) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ((generalUnequalLink D rate θ) ∘ₘ ν₀) J)
    (X : Time → Ω → Row n) (Y : Time → Ω → Row (n+1))
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hYi : ∀ᵐ ω ∂μ, ∀ t, Y t ω ∈ positiveChamber (n+1))
    (hPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[μ] fun ω => (Y t ω, X t ω)) :
    HasTwoLevelProjection μ X Y (ν₀.map Subtype.val) (unequalLevelLink D rate θ)
      (generalConditionedDensity D.eigenfunction D.p (appendParameter rate θ)) ∧
    HasTwoLevelHistoryLaw μ X Y (unequalLevelLink D rate θ) := by
  let A := interiorStrictChamber (Ioi (0 : ℝ)) (n+1)
  let Q := h.unequalUpperSemigroup
  let Λ := generalUnequalLink D rate θ
  let _ : IsMarkovKernel Λ := (h.unequal_weightedDoob_intertwining 0).1
  have hA : MeasurableSet A := (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
  let e : A → Row (n+1) := Subtype.val
  let r : Row (n+1) → A := observationIn x₀ id
  let upper : GeneralUnequalLive n → A := physicalUpperProjection x₀
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hA
  have hr : Measurable r := measurable_observationIn hA x₀ measurable_id
  have hLeft : Function.LeftInverse r e := fun x => Subtype.ext
    (observationIn_coe_of_mem x₀ id x.val x.property)
  have hUpper : Measurable upper := measurable_physicalUpperProjection isOpen_Ioi x₀
  obtain ⟨hh, _, _⟩ := h.unequal_static_inputs
  have hSupport (x : A) : ∀ᵐ z ∂Λ x, upper z = x :=
    ae_normalizedPhysicalWeightedFibreKernel_projection isOpen_Ioi (isClosed_unequalInterlacing n)
      (measurable_actualPhysicalDualSpeed h.primal_regularOn zero_lt_one 1)
      actualPhysicalDualSpeed_ne_top (hh.comp measurable_liveYProjection) x₀ x
  have hComm (s t : Time) (hst : s ≤ t) : Λ ∘ₖ Q.kernel (t-s) = J.kernel s t ∘ₖ Λ := by
    rw [hJ s t hst]
    exact (h.unequal_weightedDoob_intertwining (t-s)).2.2.2
  have hActual (t : Time) :
      (fun z : GeneralUnequalLive n => (z.val.2, z.val.1)) ∘ Z t =ᵐ[μ] fun ω => (X t ω, Y t ω) :=
    (hPair t).mono fun _ hh => congrArg Prod.swap hh
  have hUpperActual (t : Time) : e ∘ upper ∘ Z t =ᵐ[μ] Y t := by
    filter_upwards [hPair t, hYi] with ω hPair hYi
    have hh : (Z t ω).val.1 = Y t ω := congrArg Prod.fst hPair
    have hin : (Z t ω).val.1 ∈ A := by
      change (Z t ω).val.1 ∈ interiorStrictChamber (Ioi 0) (n+1)
      rw [hh, ← positiveChamber_eq_interiorStrictChamber]
      exact hYi t
    exact (physicalUpperProjection_eq_of_mem x₀ _ hin).trans hh
  constructor
  · apply hasTwoLevelProjection_of_linked_pair μ ν₀ Q J Λ e he r hr hLeft upper hUpper
      (fun z : GeneralUnequalLive n => (z.val.2, z.val.1))
      ((measurable_snd.prodMk measurable_fst).comp measurable_subtype_coe)
      hSupport hComm Z hZ hFDD X Y hY hYi hActual hUpperActual (unequalLevelLink D rate θ)
      (h.unequalLink_map_pair)
    intro x hx t ht
    have hxA : x ∈ interiorStrictChamber (Ioi 0) (n+1) :=
      positiveChamber_eq_interiorStrictChamber (n+1) ▸ hx
    rw [Q.extendThrough_apply e r he.measurable hr hLeft ht]
    exact h.unequalUpperKernel_hasDensityOn ht (r x) |>.congr_ae
      (ae_of_all _ fun y => by rw [observationIn_coe_of_mem x₀ id x hxA]; rfl)
  · let lo (z : GeneralUnequalLive n) := z.val.2
    have hlo : Measurable lo := measurable_snd.comp measurable_subtype_coe
    let K := (Λ.map lo).comap r hr
    let : IsMarkovKernel (Λ.map lo) := Kernel.IsMarkovKernel.map Λ hlo
    refine ⟨K, inferInstance, ?_, ?_⟩
    · intro y hy
      have hyA : y ∈ interiorStrictChamber (Ioi 0) (n+1) :=
        positiveChamber_eq_interiorStrictChamber (n+1) ▸ hy
      rw [show K y = (Λ.map lo) (r y) from rfl, Kernel.map_apply _ hlo]
      have hLow := h.unequalLink_map_lower (r y)
      have heq : (r y).val = y := observationIn_coe_of_mem x₀ id y hyA
      have hLow' := hLow
      change (Λ (r y)).map lo = _ at hLow'
      rw [hLow', heq]
    · intro t
      have hLowerActual (u : Time) : lo ∘ Z u =ᵐ[μ] X u :=
        (hPair u).mono fun _ h => congrArg Prod.snd h
      exact hasCondDistrib_ambientRows_of_linked_pair μ ν₀ Q J Λ e r he.measurable hr hLeft
        upper hUpper lo hlo hSupport hComm Z hZ hFDD X Y hX
        (fun u => (hY u).stronglyMeasurable) hLowerActual hUpperActual K
        (fun a => by change (Λ.map lo) (r (e a)) = (Λ.map lo) a; rw [hLeft a]) t

end MatrixBMDrift
