module

public import MatrixBMDrift.Section4StrongBesqDensitySchedule

/-! The native alternating general Section 4 row-law invariant. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBMDrift

/-- The law carried through finite recursion. Coordinate casts affect the
process only; each semigroup and its density use the same concrete width. -/
def Section4GeneralStrongRowLaw {Ω : Type*} [MeasurableSpace Ω]
    (dualP : ℝ → Time → ℝ → ℝ → ℝ) (parameter : ℕ → ℝ) (D : DiffusionFamily) (j : ℕ)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow j) : Prop :=
  ∃ Q : MarkovSemigroup (Row (j/2+1)),
    HasMarkovLaw P (fun t ω => section4StrongBesqRowEquiv j (X t ω)) Q ∧
      HasInteriorDensity Q
        (if j % 2 = 0 then
          generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (j/2+1))
        else dualConditionedDensity D
          (dualP (parameter (j/2+1)))
          (gibbsRatePrefix parameter (j/2+1)) (parameter (j/2+1)))

private theorem section4GeneralStrongRowLaw_width_iff
    {Ω : Type*} [MeasurableSpace Ω]
    (dualP : ℝ → Time → ℝ → ℝ → ℝ) (parameter : ℕ → ℝ) (D : DiffusionFamily) (j m : ℕ)
    (hdiv : j/2 = m) (hw : (j+2)/2 = m+1)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow j) :
    Section4GeneralStrongRowLaw dualP parameter D j P X ↔
      ∃ Q : MarkovSemigroup (Row (m+1)),
        HasMarkovLaw P (fun t ω => halfArrayRowEquiv hw (X t ω)) Q ∧
          HasInteriorDensity Q
            (if j % 2 = 0 then
              generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+1))
            else dualConditionedDensity D
              (dualP (parameter (m+1)))
              (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  subst m
  rfl

/-- An even native row carries the primal determinant semigroup at its
literal prefix of spectral parameters. -/
theorem section4GeneralStrongRowLaw_even_iff
    {Ω : Type*} [MeasurableSpace Ω]
    (dualP : ℝ → Time → ℝ → ℝ → ℝ) (parameter : ℕ → ℝ) (D : DiffusionFamily) (m : ℕ)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow (2*m)) :
    Section4GeneralStrongRowLaw dualP parameter D (2*m) P X ↔
      ∃ Q : MarkovSemigroup (Row (m+1)),
        HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (X t ω)) Q ∧
          HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p
            (gibbsRatePrefix parameter (m+1))) := by
  have hdiv : 2*m/2 = m := by omega
  have hmod : (2*m)%2 = 0 := by omega
  rw [section4GeneralStrongRowLaw_width_iff dualP parameter D (2*m) m hdiv (halfArrayRow_width_even m)]
  simp only [hmod,ite_true]

/-- An odd native row carries the dual determinant semigroup with its
actual killed-dual scalar density and the next spectral parameter. -/
theorem section4GeneralStrongRowLaw_odd_iff
    {Ω : Type*} [MeasurableSpace Ω] (dualP : ℝ → Time → ℝ → ℝ → ℝ) (parameter : ℕ → ℝ) (D : DiffusionFamily) (m : ℕ)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow (2*m+1)) :
    Section4GeneralStrongRowLaw dualP parameter D (2*m+1) P X ↔
      ∃ Q : MarkovSemigroup (Row (m+1)),
        HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (X t ω)) Q ∧
          HasInteriorDensity Q (dualConditionedDensity D (dualP (parameter (m+1)))
            (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  have hdiv : (2*m+1)/2 = m := by omega
  have hmod : (2*m+1)%2 ≠ 0 := by omega
  rw [section4GeneralStrongRowLaw_width_iff dualP parameter D (2*m+1) m hdiv (halfArrayRow_width_odd m)]
  simp only [hmod,ite_false]

/-- Insert a concrete primal row law into the native recursion invariant. -/
theorem Section4GeneralStrongRowLaw.of_even
    {Ω : Type*} [MeasurableSpace Ω]
    {dualP : ℝ → Time → ℝ → ℝ → ℝ} {parameter : ℕ → ℝ} {D : DiffusionFamily} {m : ℕ}
    {P : Measure Ω} {X : Time → Ω → HalfArrayRow (2*m)}
    (Q : MarkovSemigroup (Row (m+1)))
    (hMarkov : HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (X t ω)) Q)
    (hDensity : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p
      (gibbsRatePrefix parameter (m+1)))) :
    Section4GeneralStrongRowLaw dualP parameter D (2*m) P X :=
  (section4GeneralStrongRowLaw_even_iff dualP parameter D m P X).mpr ⟨Q,hMarkov,hDensity⟩

/-- Insert a concrete killed-dual row law into the native recursion invariant. -/
theorem Section4GeneralStrongRowLaw.of_odd
    {Ω : Type*} [MeasurableSpace Ω]
    {dualP : ℝ → Time → ℝ → ℝ → ℝ} {parameter : ℕ → ℝ} {D : DiffusionFamily} {m : ℕ}
    {P : Measure Ω} {X : Time → Ω → HalfArrayRow (2*m+1)}
    (Q : MarkovSemigroup (Row (m+1)))
    (hMarkov : HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (X t ω)) Q)
    (hDensity : HasInteriorDensity Q (dualConditionedDensity D (dualP (parameter (m+1)))
      (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))) :
    Section4GeneralStrongRowLaw dualP parameter D (2*m+1) P X :=
  (section4GeneralStrongRowLaw_odd_iff dualP parameter D m P X).mpr ⟨Q,hMarkov,hDensity⟩

end MatrixBMDrift
