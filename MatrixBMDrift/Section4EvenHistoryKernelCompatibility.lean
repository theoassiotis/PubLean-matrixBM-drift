module

public import MatrixBMDrift.Section4HistoryKernelCompatibility

/-! The equal-width full-history posterior in the actual finite Gibbs
row family, with its literal row and spectral parameter indices. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace MatrixBMDrift

private theorem reindexedEvenSame_congr
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (r s a b : ℕ) (h : a = b)
    (hr : (r + 2) / 2 = a + 1) (hs : (s + 2) / 2 = a + 1)
    (hr' : (r + 2) / 2 = b + 1) (hs' : (s + 2) / 2 = b + 1) :
    ((same a).map (halfArrayRowEquiv hr).symm).comap (halfArrayRowEquiv hs)
      (halfArrayRowEquiv hs).measurable =
    ((same b).map (halfArrayRowEquiv hr').symm).comap (halfArrayRowEquiv hs')
      (halfArrayRowEquiv hs').measurable := by
  subst b
  rfl

/-- The equal-width link read in the usual coordinates of its two rows. -/
theorem finiteGibbsLink_even (D : DiffusionFamily) (parameter : ℕ → ℝ) (n m : ℕ) :
    finiteGibbsLink D parameter n (2 * m) =
      ((finiteGibbsSameKernel D parameter n m).map
        (halfArrayRowEquiv (halfArrayRow_width_even m)).symm).comap
        (halfArrayRowEquiv (show (2 * m + 1 + 2) / 2 = m + 1 by omega))
        (halfArrayRowEquiv (show (2 * m + 1 + 2) / 2 = m + 1 by omega)).measurable := by
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [finiteGibbsLink, halfArrayAlternatingLink, hmod, ↓reduceDIte]
  exact reindexedEvenSame_congr (finiteGibbsSameKernel D parameter n) _ _ _ _ hdiv _ _ _ _

/-- An equal-width adjacent posterior in row coordinates is precisely the
even-index adjacent posterior required by the shared Gibbs induction. -/
theorem finiteGibbs_even_adjacent_posterior
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (m : ℕ) (hm : m + 1 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n)
    (hY : ∀ᵐ ω ∂μ, ∀ t, halfArrayRowEquiv (show (2 * m + 1 + 2) / 2 = m + 1 by omega)
      (halfArrayRowProcess X (2 * m + 1) t ω) ∈ positiveChamber (m+1))
    (hHist : HasTwoLevelHistoryLaw μ
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (halfArrayRowProcess X (2 * m) t ω))
      (fun t ω => halfArrayRowEquiv (show (2 * m + 1 + 2) / 2 = m + 1 by omega)
        (halfArrayRowProcess X (2 * m + 1) t ω))
      (equalLevelLink D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1))))
    (t : Time) :
    HasCondDistrib (halfArrayRowProcess X (2 * m) t)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * m + 1))
      ((finiteGibbsLink D parameter n (2 * m)).comap
        (fun p : Iic t → HalfArrayRow (2 * m + 1) => p ⟨t, le_rfl⟩) (measurable_pi_apply _)) μ := by
  let K := finiteGibbsSameKernel D parameter n m
  have : IsMarkovKernel K :=
    finiteGibbsSameKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD m
  have hh := hHist.condDistrib_of_kernel hY K
    (finiteGibbsSameKernel_apply D hI hcoef parameter hrate hr0 hrD m hm) t
  rw [finiteGibbsLink_even]
  let e := halfArrayRowEquiv (halfArrayRow_width_even m)
  let g := halfArrayRowEquiv (show (2 * m + 1 + 2) / 2 = m + 1 by omega)
  let lo (s : Time) (ω : Ω) : Row (m+1) := e (halfArrayRowProcess X (2 * m) s ω)
  let up (s : Time) (ω : Ω) : Row (m+1) := g (halfArrayRowProcess X (2 * m + 1) s ω)
  have h := condDistrib_reindex_rows (lo t) up e g K t hh
  have hXeq : e.symm ∘ lo t = halfArrayRowProcess X (2 * m) t :=
    funext fun ω => e.symm_apply_apply _
  have hYeq : (fun ω (s : Iic t) => g.symm (up s.val ω)) =
      InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * m + 1) :=
    funext fun ω => funext fun s => g.symm_apply_apply _
  rw [hXeq, hYeq] at h
  exact h

end MatrixBMDrift
