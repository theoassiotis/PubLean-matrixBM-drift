module

public import MatrixBMDrift.Section5RightEdge
public import MatrixBMDrift.Section4StrongBesqBasis
public import MatrixBMDrift.ReflectedItoCompatibility
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedHorizonEquation

/-! Original-driver local-canonical equations extracted directly from the
supplied array. This is the receiving Itô step toward an ActualEdgeChain;
no standalone edge equation is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Every right-edge coordinate satisfies its genuine canonical local Itô
equation on the original sample space and original Brownian coordinate.
Only the off-carrier noise is measurably extended; it agrees at all times
with the physical diffusion coefficient on the supplied probability-one event.
The basis is the ambient-relative null augmentation of the original driver
and initial-array history. -/
theorem section5RightEdge_supplied_canonicalIto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W LP UP : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W LP UP a b)
    (regular : ∀ k, ScalarDiffusionRegularOn a (b k) (Ioi 0)) :
    letI : IsProbabilityMeasure P := hRef.1
    let ℱ := section4StrongBesqBasis P W (X 0) hRef.2.1 hRef.2.2.1
    ∀ k : Level n,
      let B := fun t ω => section5RightEdge (W t ω) k
      let hB : IsBrownianReal B P := (section5RightEdge_drivers hRef).1 k
      let hBa := section4StrongBesqBasis_driver_adapted P W (X 0) hRef.2.1 hRef.2.2.1
        (section5RightEdgeParticle k)
      let hind := fun s t hst => section4StrongBesqBasis_increment_indep W (X 0)
        hRef.2.1 hRef.2.2.1 hRef.2.2.2.1 hRef.2.2.2.2.1 hRef.2.2.2.2.2.1
        (section5RightEdgeParticle k) hst
      let K := fun t ω => interiorCoefficient (Ioi 0) (fun z => Real.sqrt (2*a z))
        (section5RightEdge (X t ω) k)
      ∃ (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)),
        (∀ᵐ ω ∂P, ∀ t, K t ω=Real.sqrt (2*a (section5RightEdge (X t ω) k))) ∧
        ∀ᵐ ω ∂P, ∀ t,
          section5RightEdge (X t ω) k-section5RightEdge (X 0 ω) k-
            (∫ r in Ioc (0:ℝ) (t:ℝ), b k (section5RightEdge (X r.toNNReal ω) k))-
            section5RightEdge (LP t ω) k+section5RightEdge (UP t ω) k=
          continuousLocalIto hB ℱ hBa hind K hKa hKc t ω := by
  classical
  dsimp only
  let : IsProbabilityMeasure P := hRef.1
  let ℱ := section4StrongBesqBasis P W (X 0) hRef.2.1 hRef.2.2.1
  intro k
  let j := section5RightEdgeParticle k
  let B := fun t ω => section5RightEdge (W t ω) k
  let Y := fun t ω => section5RightEdge (X t ω) k
  let L := fun t ω => section5RightEdge (LP t ω) k
  let U := fun t ω => section5RightEdge (UP t ω) k
  let K := fun t ω => interiorCoefficient (Ioi 0) (fun z => Real.sqrt (2*a z)) (Y t ω)
  have hB : IsBrownianReal B P := (section5RightEdge_drivers hRef).1 k
  have hBa : StronglyAdapted ℱ B := section4StrongBesqBasis_driver_adapted
    P W (X 0) hRef.2.1 hRef.2.2.1 j
  have hind (s t : Time) (hst : s≤t) : Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P :=
    section4StrongBesqBasis_increment_indep W (X 0) hRef.2.1 hRef.2.2.1
      hRef.2.2.2.1 hRef.2.2.2.2.1 hRef.2.2.2.2.2.1 j hst
  have hYa : StronglyAdapted ℱ Y := by
    intro t
    have hx := (hRef.2.2.2.2.2.2.1 t).1
    exact ((continuous_apply j.2).comp_stronglyMeasurable
      ((continuous_apply j.1).comp_stronglyMeasurable hx.stronglyMeasurable)).mono
        (section4StrongBesqBasis_raw_le P W (X 0) hRef.2.1 hRef.2.2.1 t)
  have hGeom := hRef.2.2.2.2.2.2.2.1
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hGeom.mono fun _ h =>
    (continuous_apply j.2).comp ((continuous_apply j.1).comp h.2.1)
  have hYI : ∀ᵐ ω ∂P, ∀ t, Y t ω∈Ioi (0:ℝ) := hGeom.mono fun _ h t => (h.1 t).1 k |>.1 j.2
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Ioi 0) :=
    (continuousOn_const.mul (regular k).diffusion.continuousOn).sqrt
  have hKa : StronglyAdapted ℱ K := fun t =>
    ((measurable_interiorCoefficient measurableSet_Ioi hσ).comp (hYa t).measurable).stronglyMeasurable
  have hEq : ∀ᵐ ω ∂P, ∀ t, K t ω=Real.sqrt (2*a (Y t ω)) := hYI.mono fun _ h t =>
    interiorCoefficient_eq_of_mem _ (h t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hYc,hYI,hEq] with ω hc hi he
    exact (hσ.comp_continuous hc hi).congr (fun t => (he t).symm)
  have hbc : ∀ᵐ ω ∂P, Continuous (fun t => b k (Y t ω)) := by
    filter_upwards [hYc,hYI] with ω hc hi
    exact (regular k).drift.comp_continuous hc hi
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) := hGeom.mono fun _ h =>
    (h.2.2 j).1.2.1
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := hGeom.mono fun _ h =>
    (h.2.2 j).2.2.1
  let D := fun t ω => Y t ω-Y 0 ω-(∫ r in (0:ℝ)..(t:ℝ), b k (Y r.toNNReal ω))-L t ω+U t ω
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hYc,hbc,hLc,hUc] with ω hy hb hl hu
    have hInt : Continuous (fun t : Time => ∫ r in (0:ℝ)..(t:ℝ), b k (Y r.toNNReal ω)) :=
      (intervalIntegral.continuous_primitive (fun s t =>
        (hb.comp continuous_real_toNNReal).intervalIntegrable s t) 0).comp continuous_subtype_val
    exact (((hy.sub continuous_const).sub hInt).sub hl).add hu
  have hSum (t : Time) : TendstoInMeasure P (itoSum K B t) atTop (D t) := by
    apply (hRef.2.2.2.2.2.2.2.2 j t).congr_left
    intro r
    filter_upwards [hEq] with ω he
    simp only [itoSum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [he]
    rfl
  refine ⟨hKa,hKc,hEq,?_⟩
  have hItô := ae_eq_continuousLocalIto_of_itoSum hB ℱ hBa hind hKa hKc hDc hSum
  filter_upwards [hItô] with ω he t
  have he := he t
  dsimp only [D] at he
  rw [intervalIntegral.integral_of_le t.coe_nonneg] at he
  exact he

end MatrixBMDrift
