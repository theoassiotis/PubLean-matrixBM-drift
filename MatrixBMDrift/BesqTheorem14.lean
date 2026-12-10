module

public import MatrixBMDrift.BesqZeroOrdinaryCanonical
public import MatrixBMDrift.WideBesqZeroPathGenerator




@[expose] public section

open MeasureTheory Set

namespace MatrixBMDrift



theorem exists_wideBesq_zero_canonical_law {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    ∃ Q : Measure RealPath, IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, w.val 0 = 0 ∧ ∀ t : Time, 0 < t → 0 < w.val t) ∧
      HasMarkovLaw Q (fun t w => w.val t) (wideBesqMarkovSemigroup ν rate hν hrate) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y)
        (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) Q := by
  obtain ⟨P, _, hStart, hMarkov, _⟩ := exists_besqZeroOrdinary_canonical hν
  obtain ⟨Q, hQ, hSupport, hWide, hMP, _⟩ := exists_wideBesq_zero_complete_pathLaw hν hrate hMarkov
    (hStart.mono fun _ hw => hw.1) (hStart.mono fun _ hw => hw.2.1) (hStart.mono fun _ hw => hw.2.2)
  exact ⟨Q, hQ, hSupport, hWide, hMP⟩



theorem theorem14 (n : ℕ) : theorem14Statement n := by
  apply theorem14_of_wideBesq_zero_entrance
  intro δ rate hδ hrate
  have hν : 0 ≤ δ / 2 - 1 := by linarith
  have hdim : 2 * (δ / 2 - 1 + 1) = δ := by ring
  obtain ⟨Q, _, hStart, hMarkov, hMP⟩ := exists_wideBesq_zero_canonical_law hν hrate.le
  exact ⟨Q, hStart, hMarkov, by simpa only [hdim] using hMP⟩

end MatrixBMDrift
