module
public import MatrixBMDrift.Section5BesqArrayLaw
public import MatrixBMDrift.Section5BesqArrayRestartRecord

/-! Cross-basis whole continuous law of actual positions, BOTH wall pushes,
and literal Brownian drivers. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Equal initial laws determine the full joint Borel continuous record,
including the actual Brownian vector rather than only positions/pushes. -/
theorem wideBesq_supplied_array_jointContinuousLaw_eq
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) {P : Measure Ω} {Q : Measure Ξ}
    {X W L U : Time → Ω → HalfArray n} {Y V L' U' : Time → Ξ → HalfArray n}
    (hX : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (hY : IsReflectedHalfArray Q Y V L' U' (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (hInit : P.map (X 0) = Q.map (Y 0))
    {F : Ω → C(Time,BesqArrayJointRecord n)} {G : Ξ → C(Time,BesqArrayJointRecord n)}
    (hF : Measurable F) (hG : Measurable G)
    (hFR : ∀ᵐ ω ∂P, ∀ t, F ω t=besqArrayJointValue X W L U t ω)
    (hGR : ∀ᵐ ω ∂Q, ∀ t, G ω t=besqArrayJointValue Y V L' U' t ω) :
    P.map F=Q.map G := by
  obtain ⟨S,R,hP,hQ,hInput⟩ := hX.exists_input_coupling hY hInit
  let left (z : S) := z.val.1
  let right (z : S) := z.val.2
  let A (t : Time) := X t ∘ left
  let B (t : Time) := Y t ∘ right
  let D (t : Time) := W t ∘ left
  have hDriver : (fun t => V t ∘ right) = D := funext fun t => funext fun z => (hInput z).2 t |>.symm
  have hLeft := hX.pullback_measurePreserving hP
  have hRight := hY.pullback_measurePreserving hQ
  change IsReflectedHalfArray R A D (fun t => L t ∘ left) (fun t => U t ∘ left) _ _ at hLeft
  change IsReflectedHalfArray R B (fun t => V t ∘ right)
    (fun t => L' t ∘ right) (fun t => U' t ∘ right) _ _ at hRight
  rw [hDriver] at hRight
  let ν := δ/2-1
  let r : Row n := fun i => μ.val i/2
  let parameter := gibbsParameterExtension r
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hdim : 2*(ν+1) = δ := by dsimp [ν]; ring
  have hr : gibbsRatePrefix parameter n = r := gibbsRatePrefix_parameterExtension r
  have hr0 (i : Fin n) : 0 ≤ parameter i.val := by
    change 0 ≤ gibbsRatePrefix parameter n i
    rw [hr]
    exact div_nonneg (μ.property.1 i) (by norm_num)
  have hPos : ∀ᵐ z ∂R, ∀ t, A t z = B t z := by
    apply wideBesq_supplied_array_pathwise_unique hn hν parameter hr0
    · simpa only [hdim,hr] using hLeft
    · simpa only [hdim,hr] using hRight
    · exact ae_of_all _ fun z => (hInput z).1
  have hReg := hLeft.regulators_agree_of_positions hRight hPos
  have hEq : F ∘ left =ᵐ[R] G ∘ right := by
    filter_upwards [hPos,hReg,hP.quasiMeasurePreserving.ae hFR,hQ.quasiMeasurePreserving.ae hGR]
      with z hp hk hf hg
    apply ContinuousMap.ext
    intro t
    rw [Function.comp_apply,Function.comp_apply,hf t,hg t]
    have hd := (hInput z).2 t
    dsimp only [besqArrayJointValue]
    exact Prod.ext (hp t) (Prod.ext (funext fun j => congrArg (fun x => x j.1 j.2) (hk t).1)
      (Prod.ext (funext fun j => congrArg (fun x => x j.1 j.2) (hk t).2)
        (funext fun j => congrArg (fun x => x j.1 j.2) hd)))
  have hMap : R.map (F ∘ left)=R.map (G ∘ right) := Measure.map_congr hEq
  rw [← Measure.map_map hF hP.measurable,← Measure.map_map hG hQ.measurable,hP.map_eq,hQ.map_eq] at hMap
  exact hMap

end MatrixBMDrift
