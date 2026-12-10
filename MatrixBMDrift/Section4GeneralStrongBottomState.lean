module

public import MatrixBMDrift.Section4GeneralStrongStates
public import MatrixBMDrift.Section4GeneralStrongBottomRow
public import MatrixBMDrift.Section4StrongBesqArrayRecursion
public import MatrixBMDrift.Section4GeneralStrongSchedule

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBMDrift

/-- The source autonomous equation at the bottom of the strong array. -/
def Section4GeneralStrongBottomCondition
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j} {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop}
    (D : DiffusionFamily) (rate : ℝ) (S : Section4CausalRowState P F ξ noise Law 0) : Prop :=
  S.lowerPush = 0 ∧ S.upperPush = 0 ∧
    ∀ (i : Fin 1) (t : Time),
      TendstoInMeasure P
        (itoSum (fun s ω => Real.sqrt (2*D.a (S.path s ω i))) (fun s ω => noise 0 ω s i) t)
        atTop (fun ω => S.path t ω i - S.path 0 ω i -
          ∫ s in (0 : ℝ)..(t : ℝ), wideDrift D.a D.b
            (D.eigenfunction rate) (S.path s.toNNReal ω i))

/-- Start the recursive native array on the original bottom driver. -/
theorem section4GeneralStrong_construct_bottom
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n,
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map Z = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M) :
    ∃ S : Section4CausalRowState P (halfArrayDriverFiltration W Z hW hZ)
      (fun j ω => halfArrayRow (Z ω) j) (halfArrayDriverPath W)
      (fun j X => Section4GeneralStrongRowLaw dualP parameter D j P X) 0,
      Section4GeneralStrongBottomCondition D (parameter 0) S := by
  let F₀ := halfArrayDriverFiltration W Z hW hZ
  let ℱ := section4StrongBesqBasis P W Z hW hZ
  let ξ (j : ℕ) (ω : Ω) := halfArrayRow (Z ω) j
  let W₀ := halfArrayRowProcess W 0
  let j₀ := section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0
  have hrow (t : Time) (ω : Ω) : W₀ t ω 0 = W t ω j₀.1 j₀.2 :=
    section4Row_apply W (by omega) (halfArrayRow_width_even 0) t ω 0
  have hBrown : IsBrownianReal (fun t ω => W₀ t ω 0) P := by
    simpa only [hrow] using hB j₀
  have hind (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => W₀ t ω 0-W₀ s ω 0) inferInstance) (ℱ s) P := by
    simpa only [hrow] using section4StrongBesqBasis_increment_indep W Z hW hZ hB hInd hFresh j₀ hst
  have hWr : StronglyAdapted F₀ W₀ := by
    intro t
    have h : Measurable[naturalPast W t] (W t) := measurable_naturalPast W le_rfl
    exact ((measurable_halfArrayRow 0).comp
      (h.mono (show naturalPast W t ≤ F₀ t from le_sup_left) le_rfl)).stronglyMeasurable
  have hWa : StronglyAdapted ℱ W₀ := fun t =>
    (hWr t).mono (section4StrongBesqBasis_raw_le P W Z hW hZ t)
  have hZr : Measurable[F₀ 0] Z := Measurable.of_comap_le le_sup_right
  have hξr : Measurable[F₀ 0] (ξ 0) := (measurable_halfArrayRow 0).comp hZr
  have hξa : Measurable[ℱ 0] (ξ 0) :=
    hξr.mono (section4StrongBesqBasis_raw_le P W Z hW hZ 0) le_rfl
  have hInitial := finiteGibbs_initial_inHalfArray hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P (fun _ => Z) hZ M hLaw
  have hξPos : ∀ᵐ ω ∂P, ξ 0 ω ∈ positiveChamber 1 :=
    hInitial.mono fun ω hω => section4Row_positiveChamber (fun _ => Z)
      (by omega) (halfArrayRow_width_even 0) 0 ω hω
  have hr : 0 ≤ parameter 0 := hr0 ⟨0,hn⟩
  obtain ⟨X,hX0,_,hR,hGeom,_,hMarkov,hD,hIto,g,hg,hFactor⟩ :=
    exists_section4GeneralStrongBottomRow W₀ hBrown ℱ hWa hind D hI hcoef hentrance hr (hrD ⟨0,hn⟩) (hYW ⟨0,hn⟩).1
      (section4StrongBesqBasis_null_initial P W Z hW hZ) (ξ 0) hξa hξPos
  have hXa : StronglyAdapted F₀ X := fun t => ((hR t).mono
    (sup_le (naturalPast_le_filtration F₀ W₀ (fun s => (hWr s).measurable) t)
      ((hξr.mono (F₀.mono bot_le) le_rfl).comap_le)) le_rfl).stronglyMeasurable
  have hDensity : HasInteriorDensity
      (section4ScalarRowSemigroup (D.transitions (parameter 0)))
      (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter 1)) := by
    have hEq : gibbsRatePrefix parameter 1 = fun _ => parameter 0 := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    rw [hEq]
    exact hD
  let S : Section4CausalRowState P F₀ ξ (halfArrayDriverPath W)
      (fun j X => Section4GeneralStrongRowLaw dualP parameter D j P X) 0 :=
    { path := X
      lowerPush := 0
      upperPush := 0
      initial := hX0
      adapted := hXa
      lowerPush_adapted := fun _ => stronglyMeasurable_const
      upperPush_adapted := fun _ => stronglyMeasurable_const
      continuous_positive := hGeom
      lowerPush_continuous := ae_of_all _ fun _ => continuous_const
      upperPush_continuous := ae_of_all _ fun _ => continuous_const
      law := Section4GeneralStrongRowLaw.of_even _ hMarkov hDensity
      factor := section4CausalRow_bottom_factor ξ (halfArrayDriverPath W) X g hg hFactor }
  exact ⟨S,rfl,rfl,hIto⟩

end MatrixBMDrift
