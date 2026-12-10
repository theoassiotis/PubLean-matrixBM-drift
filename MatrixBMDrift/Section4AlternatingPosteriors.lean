module

public import MatrixBMDrift.Section4EvenHistoryKernelCompatibility

/-! Assemble the even- and odd-indexed posteriors of the alternating
array on the exact row family used by the finite Gibbs induction. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- Supply the adjacent posterior at every actual array level from its
two source-facing interlacing cases. -/
theorem finiteGibbs_adjacent_posteriors_of_parity
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Time → Ω → HalfArray n)
    (hEven : ∀ m, m+1 < n →
      let lo (t : Time) (ω : Ω) :=
        halfArrayRowEquiv (halfArrayRow_width_even m) (halfArrayRowProcess X (2*m) t ω)
      let up (t : Time) (ω : Ω) :=
        halfArrayRowEquiv (halfArrayRow_width_odd m) (halfArrayRowProcess X (2*m+1) t ω)
      (∀ᵐ ω ∂μ, ∀ t, up t ω ∈ positiveChamber (m+1)) ∧
      HasTwoLevelHistoryLaw μ lo up
        (equalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))))
    (hOdd : ∀ m, m+1 < n →
      let lo (t : Time) (ω : Ω) :=
        halfArrayRowEquiv (halfArrayRow_width_odd m) (halfArrayRowProcess X (2*m+1) t ω)
      let up (t : Time) (ω : Ω) :=
        halfArrayRowEquiv (show (2*m+2+2)/2 = m+2 by omega)
          (halfArrayRowProcess X (2*m+2) t ω)
      (∀ᵐ ω ∂μ, ∀ t, up t ω ∈ positiveChamber (m+2)) ∧
      HasTwoLevelHistoryLaw μ lo up
        (unequalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))))
    (t : Time) (k : ℕ) (hk : k < 2*n-2) :
    HasCondDistrib (halfArrayRowProcess X k t) (rowHistory (halfArrayRowProcess X) t (k+1))
      ((finiteGibbsLink D parameter n k).comap
        (fun p : Iic t → HalfArrayRow (k+1) => p ⟨t, le_rfl⟩) (measurable_pi_apply _)) μ := by
  by_cases he : k % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m := ⟨k/2, by omega⟩
    have hm : m+1 < n := by omega
    exact finiteGibbs_even_adjacent_posterior D hI hcoef hzero hentrance
      parameter hrate hr0 hrD m hm μ X (hEven m hm).1 (hEven m hm).2 t
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
    have hm : m+1 < n := by omega
    exact finiteGibbs_odd_adjacent_posterior D hI hcoef hzero hentrance
      parameter hrate hr0 hrD m hm μ X (hOdd m hm).1 (hOdd m hm).2 t

end MatrixBMDrift
