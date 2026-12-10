module

public import MatrixBMDrift.Section4AmbientReadout
public import MatrixBMDrift.UpstreamAdjacentLinks
public import InterlacingDiffusions.Kernel.ConditionalLink
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Recover the strict-chamber initial conditional law and identify
typed transitions from the corresponding ambient densities. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon

namespace MatrixBMDrift

/-- Transport a Gibbs initial pair to the live carrier. This applies
to either adjacent interlacing convention. -/
theorem section4_initial_condDistrib_of_live_pair
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {weak : Set (Row m × Row n)}
    (μ : Measure Ω) (M : Measure (Row m)) [IsProbabilityMeasure M]
    (hM : M (positiveChamber m)ᶜ = 0)
    (X : Ω → Row n) (Y : Ω → Row m) (hX : Measurable X) (hY : Measurable Y)
    (link : Row m → Measure (Row n))
    (hInit : μ.map (fun ω => (X ω, Y ω)) = twoLevelLaw M link)
    (x₀ : interiorStrictChamber (Ioi 0) m) (y₀ : interiorStrictChamber (Ioi 0) n)
    (Λ : Kernel (interiorStrictChamber (Ioi 0) m) (interlacingLiveSet weak (Ioi 0) (Ioi 0)))
    [IsMarkovKernel Λ]
    (hPair : ∀ x, (Λ x).map (fun z => (z.val.2, z.val.1)) =
      (link x.val).map (fun y => (y, x.val)))
    (hFibre : ∀ x, ∀ᵐ z ∂Λ x, z.val.1 = x.val) :
    μ.map Y = M ∧
    HasCondDistrib (observationIn y₀ id ∘ X) (observationIn x₀ id ∘ Y)
      (Λ.map liveYProjection) μ := by
  let A := interiorStrictChamber (Ioi (0 : ℝ)) m
  let rU : Row m → A := observationIn x₀ id
  let rL : Row n → interiorStrictChamber (Ioi 0) n := observationIn y₀ id
  let upper : (interlacingLiveSet weak (Ioi 0) (Ioi 0)) → A := physicalUpperProjection x₀
  let e : A → Row m := Subtype.val
  let read (z : (interlacingLiveSet weak (Ioi 0) (Ioi 0))) := (z.val.2, z.val.1)
  let M₀ := M.map rU
  have hA : MeasurableSet A := (isOpen_interiorStrictChamber isOpen_Ioi m).measurableSet
  have hrU : Measurable rU := measurable_observationIn hA x₀ measurable_id
  have hrL : Measurable rL :=
    measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi n).measurableSet y₀ measurable_id
  have hRead : Measurable read := (measurable_snd.prodMk measurable_fst).comp measurable_subtype_coe
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hA
  have hUpper : Measurable upper := measurable_physicalUpperProjection isOpen_Ioi x₀
  have hLproj : Measurable (liveYProjection : (interlacingLiveSet weak (Ioi 0) (Ioi 0)) → _) := measurable_liveYProjection
  let : IsProbabilityMeasure M₀ := (Measure.isProbabilityMeasure_map_iff hrU.aemeasurable).mpr inferInstance
  have hSupports : ∀ᵐ y ∂M, y ∈ A := by
    change ∀ᵐ y ∂M, y ∈ interiorStrictChamber (Ioi 0) m
    rw [← positiveChamber_eq_interiorStrictChamber, ae_iff]
    exact hM
  have hRecover : M₀.map e = M := by
    rw [Measure.map_map he.measurable hrU]
    exact (Measure.map_congr (hSupports.mono fun y hy =>
      observationIn_coe_of_mem x₀ id y hy)).trans Measure.map_id
  let lift (y : Row m) := (link y).map (fun x => (x, y))
  have hLink (x : A) : (Λ.map read) x = lift (e x) :=
    (Kernel.map_apply _ hRead x).trans (hPair x)
  have hlift : AEMeasurable lift (M₀.map e) :=
    he.aemeasurable_map_iff.mpr ((show Measurable (lift ∘ e) from
      (show lift ∘ e = (Λ.map read : A → Measure (Row n × Row m)) from
        funext fun x => (hLink x).symm) ▸ (Λ.map read).measurable).aemeasurable)
  have hRaw : (Λ ∘ₘ M₀).map read = μ.map (fun ω => (X ω, Y ω)) := by
    rw [Measure.map_comp _ _ hRead, hInit, twoLevelLaw, ← hRecover,
      Measure.bind_map he.measurable.aemeasurable hlift]
    exact Measure.bind_congr_right (ae_of_all _ hLink)
  have hSupport (x : A) : ∀ᵐ z ∂Λ x, upper z = x := by
    filter_upwards [hFibre x] with z hz
    apply Subtype.ext
    simpa only [hz] using
      physicalUpperProjection_eq_of_mem x₀ z (hz.symm ▸ x.property)
  have hTop : μ.map Y = M := by
    have h := congrArg (fun ξ : Measure (Row n × Row m) => ξ.map Prod.snd) hRaw
    rw [Measure.map_map measurable_snd hRead,
      Measure.map_map measurable_snd (hX.prodMk hY)] at h
    have hMap : (Λ.map (Prod.snd ∘ read)) = Kernel.deterministic e he.measurable := by
      ext1 x
      rw [Kernel.map_apply _ (measurable_snd.comp hRead), Kernel.deterministic_apply]
      change (Λ x).map (fun z : (interlacingLiveSet weak (Ioi 0) (Ioi 0)) => z.val.1) = Measure.dirac x.val
      rw [Measure.map_congr (hFibre x), Measure.map_const, measure_univ, one_smul]
    rw [Measure.map_comp _ _ (measurable_snd.comp hRead), hMap,
      Measure.deterministic_comp_eq_map, hRecover] at h
    exact h.symm
  refine ⟨hTop, ⟨((hrU.comp hY).prodMk (hrL.comp hX)).aemeasurable, ?_⟩⟩
  have hTypedTop : μ.map (rU ∘ Y) = M₀ := by
    rw [← Measure.map_map hrU hY, hTop]
  let typed (z : Row n × Row m) := (rU z.2, rL z.1)
  have hTyped : Measurable typed := (hrU.comp measurable_snd).prodMk (hrL.comp measurable_fst)
  have hReadEq : (typed ∘ read) = fun z : (interlacingLiveSet weak (Ioi 0) (Ioi 0)) => (upper z, liveYProjection z) := by
    funext z
    apply Prod.ext
    · change rU z.val.1 = upper z
      rfl
    · change rL z.val.2 = liveYProjection z
      apply Subtype.ext
      exact observationIn_coe_of_mem y₀ id z.val.2 (liveYProjection z).property
  have h := congrArg (fun ξ : Measure (Row n × Row m) => ξ.map typed) hRaw
  rw [Measure.map_map hTyped hRead,
    Measure.map_map hTyped (hX.prodMk hY), hReadEq] at h
  rw [hTypedTop]
  refine h.symm.trans ?_
  have hGraph : Measurable (fun z : (interlacingLiveSet weak (Ioi 0) (Ioi 0)) => (upper z, z)) :=
    hUpper.prodMk measurable_id
  rw [Measure.compProd_map hLproj, ← link_joint_law M₀ Λ hUpper hSupport,
    Measure.map_map (measurable_id.prodMap hLproj) hGraph]
  rfl


/-- Identical ambient densities on the strict chamber identify a
typed transition, with its time-zero value supplied by the semigroup law. -/
theorem chamberKernel_readout_of_common_density {n : ℕ}
    (Q : MarkovSemigroup (Row n))
    (R : MarkovSemigroup (interiorStrictChamber (Ioi 0) n))
    (d : Time → Row n → Row n → ℝ)
    (hQ : HasInteriorDensity Q d)
    (hR : ∀ (x : interiorStrictChamber (Ioi 0) n) (t : Time), 0 < t →
      HasDensityOn ((R.kernel t x).map Subtype.val) volume (positiveChamber n) (d t x.val))
    (y₀ : interiorStrictChamber (Ioi 0) n) (t : Time) (x : Row n) (hx : x ∈ positiveChamber n) :
    (Q.kernel t x).map (observationIn y₀ id) = R.kernel t (observationIn y₀ id x) := by
  have hRead : Measurable (observationIn y₀ id) :=
    measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi n).measurableSet y₀ measurable_id
  let X : interiorStrictChamber (Ioi 0) n := ⟨x, positiveChamber_eq_interiorStrictChamber n ▸ hx⟩
  have hX : observationIn y₀ id x = X := Subtype.ext (observationIn_coe_of_mem y₀ id x X.property)
  rw [hX]
  by_cases ht : 0 < t
  · have hEq : Q.kernel t x = (R.kernel t X).map Subtype.val :=
      (hQ x hx t ht).2.2.trans (hR X t ht).2.2.symm
    rw [hEq, Measure.map_map hRead measurable_subtype_coe]
    have hId : (observationIn y₀ id) ∘ (Subtype.val : interiorStrictChamber (Ioi 0) n → Row n) = id := by
      funext y
      exact Subtype.ext (observationIn_coe_of_mem y₀ id y.val y.property)
    rw [hId, Measure.map_id]
  · have hz : t = 0 := le_antisymm (not_lt.mp ht) bot_le
    subst t
    rw [Q.zero, R.zero, Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' hRead, hX]

end MatrixBMDrift
