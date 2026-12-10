module

public import MatrixBMDrift.Section4GeneralStrongExistence
public import MatrixBMDrift.Section4GeneralStrongUniqueness

/-! Original-basis strong existence and position uniqueness in the full
general Section 4 setting, with the literal supplied initial array. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBMDrift

/-- The exact strong Gibbs solution contract from Proposition 4.17, for
the general diffusion family and the supplied independent Brownian basis. -/
theorem section4GeneralStrongGibbsSolution
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (rate : Row n)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i,
      let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0) :
    HasStrongGibbsSolution (Ω := Ω) hn D.a D.b D.eigenfunction rate M := by
  intro P Z W hP hZ hW hB hInd hFresh hInit
  let : IsProbabilityMeasure P := hP
  let parameter := gibbsParameterExtension rate
  have hparam : gibbsRatePrefix parameter n = rate := gibbsRatePrefix_parameterExtension rate
  have hpoint (i : Fin n) : parameter i.val = rate i := congrFun hparam i
  have hrate' : StrictMono (gibbsRatePrefix parameter n) := by
    rw [hparam]
    exact hrate
  have hr0' (i : Fin n) : 0 ≤ parameter i.val := (hpoint i).symm ▸ hr0 i
  have hrD' (i : Fin n) : D.IsAdmissibleAt (parameter i.val) := (hpoint i).symm ▸ hrD i
  have hYW' (i : Fin n) :
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z) :=
    (hpoint i).symm ▸ hYW i
  have hDual' (i : Fin n) : IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (parameter i.val))) (dualP (parameter i.val)) :=
    (hpoint i).symm ▸ hDual i
  have hInit' : P.map Z =
      gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M := by
    rw [hparam]
    exact hInit
  obtain ⟨X,LP,UP,hX0,hRef⟩ := exists_section4GeneralStrong_original_array hn D hI hcoef
    hzero hentrance parameter hrate' hr0' hrD' hYW' dualP hDual'
    P Z W hZ hW hB hInd hFresh M hM hInit'
  refine ⟨X,LP,UP,hX0,?_,?_⟩
  · simpa only [hparam] using hRef
  · intro Y L U hY0 hYRef
    have hYRef' : IsReflectedHalfArray P Y W L U D.a
        (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)) := by
      rw [hparam]
      exact hYRef
    have hSame : X 0 =ᵐ[P] Y 0 := by
      rw [hX0]
      exact Filter.EventuallyEq.symm hY0
    exact section4General_supplied_array_pathwise_unique hn D hI hcoef parameter
      hr0' hrD' hYW' hRef hYRef' hSame

end MatrixBMDrift
