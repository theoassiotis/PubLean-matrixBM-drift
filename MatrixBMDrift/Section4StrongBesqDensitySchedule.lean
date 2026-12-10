module

public import MatrixBMDrift.Section4ArrayRowGeometry
public import MatrixBMDrift.BesqKilledDualFamily

/-! The native alternating row-law invariant, with concrete parity
eliminators and the actual BESQ killed-dual density at nonnegative rates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBMDrift

/-- The actual scalar killed-dual density at nonnegative parameters,
with an unused zero extension outside those parameter values. -/
def section4StrongBesqDualDensity (ν θ : ℝ) : Time → ℝ → ℝ → ℝ :=
  if h : 0 ≤ ν ∧ 0 ≤ θ then wideBesqKilledDualDensity h.1 h.2 else 0

@[simp] theorem section4StrongBesqDualDensity_eq {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    section4StrongBesqDualDensity ν θ = wideBesqKilledDualDensity hν hθ := by
  simp only [section4StrongBesqDualDensity,dite_eq_left (show 0 ≤ ν ∧ 0 ≤ θ from ⟨hν,hθ⟩)]

/-- The fixed concrete-width coordinates of a native alternating row. -/
def section4StrongBesqRowEquiv (j : ℕ) : HalfArrayRow j ≃ᵐ Row (j/2+1) :=
  halfArrayRowEquiv (by omega)

/-- The law carried through finite recursion. Coordinate casts affect the
process only; each semigroup and its density use the same concrete width. -/
def Section4StrongBesqRowLaw {Ω : Type*} [MeasurableSpace Ω]
    (ν : ℝ) (parameter : ℕ → ℝ) (D : DiffusionFamily) (j : ℕ)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow j) : Prop :=
  ∃ Q : MarkovSemigroup (Row (j/2+1)),
    HasMarkovLaw P (fun t ω => section4StrongBesqRowEquiv j (X t ω)) Q ∧
      HasInteriorDensity Q
        (if j % 2 = 0 then
          generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (j/2+1))
        else dualConditionedDensity D
          (section4StrongBesqDualDensity ν (parameter (j/2+1)))
          (gibbsRatePrefix parameter (j/2+1)) (parameter (j/2+1)))

private theorem section4StrongBesqRowLaw_width_iff
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : ℝ) (parameter : ℕ → ℝ) (D : DiffusionFamily) (j m : ℕ)
    (hdiv : j/2 = m) (hw : (j+2)/2 = m+1)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow j) :
    Section4StrongBesqRowLaw ν parameter D j P X ↔
      ∃ Q : MarkovSemigroup (Row (m+1)),
        HasMarkovLaw P (fun t ω => halfArrayRowEquiv hw (X t ω)) Q ∧
          HasInteriorDensity Q
            (if j % 2 = 0 then
              generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+1))
            else dualConditionedDensity D
              (section4StrongBesqDualDensity ν (parameter (m+1)))
              (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  subst m
  rfl

/-- An even native row carries the primal determinant semigroup at its
literal prefix of spectral parameters. -/
theorem section4StrongBesqRowLaw_even_iff
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : ℝ) (parameter : ℕ → ℝ) (D : DiffusionFamily) (m : ℕ)
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow (2*m)) :
    Section4StrongBesqRowLaw ν parameter D (2*m) P X ↔
      ∃ Q : MarkovSemigroup (Row (m+1)),
        HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (X t ω)) Q ∧
          HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p
            (gibbsRatePrefix parameter (m+1))) := by
  have hdiv : 2*m/2 = m := by omega
  have hmod : (2*m)%2 = 0 := by omega
  rw [section4StrongBesqRowLaw_width_iff ν parameter D (2*m) m hdiv (halfArrayRow_width_even m)]
  simp only [hmod,ite_true]

/-- An odd native row carries the dual determinant semigroup with its
actual killed-dual scalar density and the next spectral parameter. -/
theorem section4StrongBesqRowLaw_odd_iff
    {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ} (hν : 0 ≤ ν)
    (parameter : ℕ → ℝ) (D : DiffusionFamily) (m : ℕ) (hθ : 0 ≤ parameter (m+1))
    (P : Measure Ω) (X : Time → Ω → HalfArrayRow (2*m+1)) :
    Section4StrongBesqRowLaw ν parameter D (2*m+1) P X ↔
      ∃ Q : MarkovSemigroup (Row (m+1)),
        HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (X t ω)) Q ∧
          HasInteriorDensity Q (dualConditionedDensity D (wideBesqKilledDualDensity hν hθ)
            (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  have hdiv : (2*m+1)/2 = m := by omega
  have hmod : (2*m+1)%2 ≠ 0 := by omega
  rw [section4StrongBesqRowLaw_width_iff ν parameter D (2*m+1) m hdiv (halfArrayRow_width_odd m)]
  simp only [hmod,ite_false,section4StrongBesqDualDensity_eq hν hθ]

/-- Insert a concrete primal row law into the native recursion invariant. -/
theorem Section4StrongBesqRowLaw.of_even
    {Ω : Type*} [MeasurableSpace Ω]
    {ν : ℝ} {parameter : ℕ → ℝ} {D : DiffusionFamily} {m : ℕ}
    {P : Measure Ω} {X : Time → Ω → HalfArrayRow (2*m)}
    (Q : MarkovSemigroup (Row (m+1)))
    (hMarkov : HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (X t ω)) Q)
    (hDensity : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p
      (gibbsRatePrefix parameter (m+1)))) :
    Section4StrongBesqRowLaw ν parameter D (2*m) P X :=
  (section4StrongBesqRowLaw_even_iff ν parameter D m P X).mpr ⟨Q,hMarkov,hDensity⟩

/-- Insert a concrete killed-dual row law into the native recursion invariant. -/
theorem Section4StrongBesqRowLaw.of_odd
    {Ω : Type*} [MeasurableSpace Ω]
    {ν : ℝ} (hν : 0 ≤ ν) {parameter : ℕ → ℝ} {D : DiffusionFamily} {m : ℕ}
    (hθ : 0 ≤ parameter (m+1))
    {P : Measure Ω} {X : Time → Ω → HalfArrayRow (2*m+1)}
    (Q : MarkovSemigroup (Row (m+1)))
    (hMarkov : HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (X t ω)) Q)
    (hDensity : HasInteriorDensity Q (dualConditionedDensity D (wideBesqKilledDualDensity hν hθ)
      (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))) :
    Section4StrongBesqRowLaw ν parameter D (2*m+1) P X :=
  (section4StrongBesqRowLaw_odd_iff hν parameter D m hθ P X).mpr ⟨Q,hMarkov,hDensity⟩

end MatrixBMDrift
