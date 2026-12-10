module

public import MatrixBMDrift.Interacting
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedCanonicalGeometry

/-! Interval-contact regulators have the literal Stieltjes wall support
required by the reflected equations. Position and wall continuity come from
the continuous canonical readouts. The interval-to-measure implication uses
`InterlacingDiffusions.Stochastic.ae_contact_of_stieltjes_eq_on_intervals`. 


-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace MatrixBMDrift

/-- Interval-contact regulation implies Stieltjes support on the optional
wall. Continuity of position and each present wall supplies the continuous
gap needed to detect contacts between observation times. -/
theorem IsWallRegulator.stieltjes_ae_wall
    {position K : Time → ℝ} {wall : Option (Time → ℝ)}
    (hR : IsWallRegulator position wall K) (hPosition : Continuous position)
    (hWall : ∀ b ∈ wall, Continuous b) (push : StieltjesFunction Time)
    (hPush : ∀ t, push t = K t) :
    ∀ᵐ t ∂push.measure, ∃ b ∈ wall, position t = b t := by
  have hFun : (push : Time → ℝ) = K := funext hPush
  have hCont : Continuous (push : Time → ℝ) := hFun ▸ hR.2.1
  cases wall with
  | none =>
    have hz : push = 0 := by
      apply StieltjesFunction.ext
      intro t
      exact (hPush t).trans (hR.2.2.2.1 rfl t)
    rw [hz, StieltjesFunction.measure_zero]
    simp
  | some b =>
    have hb : Continuous b := hWall b (by simp)
    have hc := ae_contact_of_stieltjes_eq_on_intervals push hCont (hPosition.sub hb) (by
      intro s t hst hAway
      have he := hR.2.2.2.2 b (by simp) s t hst (fun r hr => sub_ne_zero.mp (hAway r hr))
      exact (hPush s).trans (he.symm.trans (hPush t).symm))
    filter_upwards [hc] with t ht
    exact ⟨b, by simp, sub_eq_zero.mp ht⟩

/-- The receiving regulator condition applies to the actual pinned canonical
Stieltjes function, including its exceptional-path default convention. -/
theorem IsWallRegulator.canonicalPathRegulator_ae_wall
    {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (push : C(E,ℝ)) (f : C(Time,E)) {position : Time → ℝ} {wall : Option (Time → ℝ)}
    (hR : IsWallRegulator position wall (fun t => push (f t)))
    (hPosition : Continuous position) (hWall : ∀ b ∈ wall, Continuous b) :
    ∀ᵐ t ∂(canonicalPathRegulator push f).measure, ∃ b ∈ wall, position t = b t := by
  apply hR.stieltjes_ae_wall hPosition hWall (canonicalPathRegulator push f)
  intro t
  exact congrFun (canonicalPathRegulator_eq hR.2.2.1) t

/-- Fixed-path consumer for continuous position, push, and optional wall
readouts. It returns support on the exact specified wall readout. -/
theorem canonicalPathRegulator_ae_optional_wall
    {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (position push : C(E,ℝ)) (wall : Option C(E,ℝ)) (f : C(Time,E))
    (hR : IsWallRegulator (fun t => position (f t))
      (wall.map fun b t => b (f t)) (fun t => push (f t))) :
    ∀ᵐ t ∂(canonicalPathRegulator push f).measure,
      ∃ b ∈ wall, position (f t) = b (f t) := by
  have hWall : ∀ b ∈ (wall.map fun w t => w (f t)), Continuous b := by
    intro b hb
    rcases Option.mem_map.mp hb with ⟨w,hw,rfl⟩
    exact w.continuous.comp f.continuous
  have h := hR.canonicalPathRegulator_ae_wall push f
    (position.continuous.comp f.continuous) hWall
  filter_upwards [h] with t ht
  rcases ht with ⟨b,hb,he⟩
  rcases Option.mem_map.mp hb with ⟨w,hw,rfl⟩
  exact ⟨w,hw,he⟩

/-- Both receiving wall-index regulators on a fixed canonical path have the
literal lower and upper Stieltjes contact supports. -/
theorem canonicalPathRegulators_ae_indexed_walls
    {E ι κ : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (position lowerPush upperPush : ι → C(E,ℝ)) (wall : κ → C(E,ℝ))
    (lower upper : ι → Option κ) (f : C(Time,E))
    (hLower : ∀ i, IsWallRegulator (fun t => position i (f t))
      ((lower i).map fun j t => wall j (f t)) (fun t => lowerPush i (f t)))
    (hUpper : ∀ i, IsWallRegulator (fun t => position i (f t))
      ((upper i).map fun j t => wall j (f t)) (fun t => upperPush i (f t))) :
    ∀ i,
      (∀ᵐ t ∂(canonicalPathRegulator (lowerPush i) f).measure,
        ∃ j, lower i = some j ∧ position i (f t) = wall j (f t)) ∧
      (∀ᵐ t ∂(canonicalPathRegulator (upperPush i) f).measure,
        ∃ j, upper i = some j ∧ position i (f t) = wall j (f t)) := by
  intro i
  constructor
  · have h := (hLower i).canonicalPathRegulator_ae_wall (lowerPush i) f
      ((position i).continuous.comp f.continuous) (by
        intro b hb
        rcases Option.mem_map.mp hb with ⟨j,hj,rfl⟩
        exact (wall j).continuous.comp f.continuous)
    filter_upwards [h] with t ht
    rcases ht with ⟨b,hb,he⟩
    rcases Option.mem_map.mp hb with ⟨j,hj,rfl⟩
    exact ⟨j,Option.mem_def.mp hj,he⟩
  · have h := (hUpper i).canonicalPathRegulator_ae_wall (upperPush i) f
      ((position i).continuous.comp f.continuous) (by
        intro b hb
        rcases Option.mem_map.mp hb with ⟨j,hj,rfl⟩
        exact (wall j).continuous.comp f.continuous)
    filter_upwards [h] with t ht
    rcases ht with ⟨b,hb,he⟩
    rcases Option.mem_map.mp hb with ⟨j,hj,rfl⟩
    exact ⟨j,Option.mem_def.mp hj,he⟩

end MatrixBMDrift
