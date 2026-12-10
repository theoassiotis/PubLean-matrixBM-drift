module

public import MatrixBMDrift.BesqGibbsInitialization
public import MatrixBMDrift.BesqKilledDualLaw

/-! The checked canonical BESQ dual supplies the scalar-law input to the
specialization of Proposition 4.17 in Theorem 1.7. -/

@[expose] public section

namespace MatrixBMDrift

/-- The only remaining premise in the BESQ specialization is the general
alternating reflected-array result of Section 4. -/
theorem theorem17_of_section4 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hSection4 : section4Statement n (Ω := Ω)) : theorem17Statement n (Ω := Ω) := by
  apply theorem17_of_section4_and_killedDual hSection4
  intro δ rate hδ hrate
  have hν : 0 ≤ δ / 2 - 1 := by linarith
  have hdim : 2 * (δ / 2 - 1 + 1) = δ := by ring
  exact ⟨wideBesqKilledDualDensity hν hrate, by
    simpa only [hdim] using wideBesq_isKilledDualDensity hν hrate⟩

end MatrixBMDrift
