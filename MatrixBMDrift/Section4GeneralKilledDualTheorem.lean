module

public import MatrixBMDrift.Section4GeneralKilledDual
public import MatrixBMDrift.Section4Theorem




@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixBMDrift

/-- The full general Section-4 theorem needs no supplied killed-dual witness.
One actual dual density family works for every Gibbs initialization, the
original-basis strong construction, and every supplied reflected array law. -/
theorem section4_without_supplied_dual
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0<n)
    (D : DiffusionFamily) (rate : Row n)
    (hI : D.interval=Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (he : EntranceZeroNaturalInfinity D.a D.b)
    (hstrict : StrictMono rate) (hr : ∀ i, 0≤rate i)
    (hD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z)) :
    ∃ dualP : ℝ → Time → ℝ → ℝ → ℝ,
      (∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
        (dualP (rate i))) ∧
      ∀ M : Measure (Row n), IsProbabilityMeasure M → M (positiveChamber n)ᶜ=0 →
        IsProbabilityMeasure (gibbsLaw hn D.a D.b D.eigenfunction rate M) ∧
        (gibbsLaw hn D.a D.b D.eigenfunction rate M).map (topRow hn)=M ∧
        HasStrongGibbsSolution (Ω := Ω) hn D.a D.b D.eigenfunction rate M ∧
        ∀ (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n),
          P.map (X 0)=gibbsLaw hn D.a D.b D.eigenfunction rate M →
          IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate) →
          ∃ (Qtop : MarkovSemigroup (Row n))
              (Q : (k : Level n) → MarkovSemigroup (Row (rowWidth k))),
            HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Qtop ∧
            (∀ x∈positiveChamber n, ∀ t : Time, 0<t →
              HasDensityOn (Qtop.kernel t x) volume (positiveChamber n)
                (generalConditionedDensity D.eigenfunction D.p rate t x)) ∧
            (∀ k, HasMarkovLaw P (fun t ω => X t ω k) (Q k) ∧
              ∀ x∈positiveChamber (rowWidth k), ∀ t : Time, 0<t →
                HasDensityOn ((Q k).kernel t x) volume (positiveChamber (rowWidth k))
                  (levelDensity D rate dualP k t x)) ∧
            ∀ T : Time, P.map (X T)=gibbsLaw hn D.a D.b D.eigenfunction rate
              (M.bind (Qtop.kernel T)) := by
  obtain ⟨dualP,hdual⟩ := hcoef.exists_section4GeneralKilledDualDensities hI he rate hr hD
    (fun i => (hYW i).1)
  exact ⟨dualP,hdual,fun M hM hsupport =>
    section4 (Ω := Ω) n hn D rate hI hcoef hzero he hstrict hr hD hYW dualP hdual M hM hsupport⟩

end MatrixBMDrift
