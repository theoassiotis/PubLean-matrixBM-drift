module

public import MatrixBMDrift.HalfArrayGibbsIdentification
public import MatrixBMDrift.Section4AmbientReadout

/-! Use a checked adjacent posterior with the concrete kernel and coordinate
indexing of the receiving multilevel induction. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace MatrixBMDrift

/-- The history posterior determines every Borel Markov extension of the
same normalized link on the occupied strict chamber. -/
theorem HasTwoLevelHistoryLaw.condDistrib_of_kernel
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Time → Ω → Row n} {Y : Time → Ω → Row m}
    {link : Row m → Measure (Row n)} (h : HasTwoLevelHistoryLaw μ X Y link)
    (hY : ∀ᵐ ω ∂μ, ∀ t, Y t ω ∈ positiveChamber m)
    (K : Kernel (Row m) (Row n)) [IsMarkovKernel K] (hK : ∀ y ∈ positiveChamber m, K y = link y)
    (t : Time) :
    HasCondDistrib (X t) (fun ω (s : Iic t) => Y s.val ω)
      (K.comap (fun p : Iic t → Row m => p ⟨t, le_rfl⟩) (measurable_pi_apply _)) μ := by
  obtain ⟨L, hL, hLk, hLaw⟩ := h
  let : IsMarkovKernel L := hL
  let hist (ω : Ω) (s : Iic t) := Y s.val ω
  let last (p : Iic t → Row m) := p ⟨t, le_rfl⟩
  have hlast : Measurable last := measurable_pi_apply _
  have ht : ∀ᵐ p ∂μ.map hist, last p ∈ positiveChamber m :=
    (ae_map_iff (hLaw t).aemeasurable_fst
      ((isOpen_orderedIn (n := m) isOpen_Ioi).measurableSet.preimage hlast)).mpr
      (hY.mono fun _ h => h t)
  refine ⟨(hLaw t).aemeasurable, (hLaw t).map_eq.trans ?_⟩
  apply Measure.compProd_congr
  exact ht.mono fun p hp => (hLk _ hp).trans (hK _ hp).symm

/-- Reindex the two observed rows and every evaluation of the upper history. -/
theorem condDistrib_reindex_rows
    {Ω A B E G : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → A) (Y : Time → Ω → B) (e : E ≃ᵐ A) (g : G ≃ᵐ B)
    (K : Kernel B A) [IsMarkovKernel K] (t : Time)
    (h : HasCondDistrib X (fun ω (s : Iic t) => Y s.val ω)
      (K.comap (fun p : Iic t → B => p ⟨t, le_rfl⟩) (measurable_pi_apply _)) μ) :
    HasCondDistrib (e.symm ∘ X) (fun ω (s : Iic t) => g.symm (Y s.val ω))
      ((((K.map e.symm).comap g g.measurable)).comap (fun p : Iic t → G => p ⟨t, le_rfl⟩)
        (measurable_pi_apply _)) μ := by
  let hG := MeasurableEquiv.piCongrRight (fun _ : Iic t => g.symm)
  have hp := h.comp_left e.symm.measurable
  have hpg := hp.measurableEquiv_comp_right hG
  have hKernel :
      (((K.comap (fun p : Iic t → B => p ⟨t, le_rfl⟩) (measurable_pi_apply _)).map e.symm).comap
        hG.symm hG.symm.measurable) =
      (((K.map e.symm).comap g g.measurable).comap (fun p : Iic t → G => p ⟨t, le_rfl⟩)
        (measurable_pi_apply _)) := by
    ext p S hS
    simp only [Kernel.comap_apply, Kernel.map_apply _ e.symm.measurable]
    rfl
  rw [hKernel] at hpg
  exact hpg

/-- A growing adjacent posterior in row coordinates is precisely the
odd-index adjacent posterior required by the shared Gibbs induction. -/
theorem finiteGibbs_odd_adjacent_posterior
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (m : ℕ) (hm : m + 1 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n)
    (hY : ∀ᵐ ω ∂μ, ∀ t, halfArrayRowEquiv (show (2 * m + 2 + 2) / 2 = m + 2 by omega)
      (halfArrayRowProcess X (2 * m + 2) t ω) ∈ positiveChamber (m+2))
    (hHist : HasTwoLevelHistoryLaw μ
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (halfArrayRowProcess X (2 * m + 1) t ω))
      (fun t ω => halfArrayRowEquiv (show (2 * m + 2 + 2) / 2 = m + 2 by omega)
        (halfArrayRowProcess X (2 * m + 2) t ω))
      (unequalLevelLink D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1))))
    (t : Time) :
    HasCondDistrib (halfArrayRowProcess X (2 * m + 1) t)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * m + 1 + 1))
      ((finiteGibbsLink D parameter n (2 * m + 1)).comap
        (fun p : Iic t → HalfArrayRow (2 * m + 1 + 1) => p ⟨t, le_rfl⟩) (measurable_pi_apply _)) μ := by
  let K := finiteGibbsGrowKernel D parameter n m
  have : IsMarkovKernel K :=
    finiteGibbsGrowKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD m
  have hh := hHist.condDistrib_of_kernel hY K
    (finiteGibbsGrowKernel_apply D hI hcoef parameter hrate hr0 hrD m hm) t
  rw [finiteGibbsLink_odd]
  let e := halfArrayRowEquiv (halfArrayRow_width_odd m)
  let g := halfArrayRowEquiv (show (2 * m + 2 + 2) / 2 = m + 2 by omega)
  let lo (s : Time) (ω : Ω) : Row (m+1) := e (halfArrayRowProcess X (2 * m + 1) s ω)
  let up (s : Time) (ω : Ω) : Row (m+2) := g (halfArrayRowProcess X (2 * m + 2) s ω)
  have h := condDistrib_reindex_rows (lo t) up e g K t hh
  have hXeq : e.symm ∘ lo t = halfArrayRowProcess X (2 * m + 1) t :=
    funext fun ω => e.symm_apply_apply _
  have hYeq : (fun ω (s : Iic t) => g.symm (up s.val ω)) =
      InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * m + 1 + 1) :=
    funext fun ω => funext fun s => g.symm_apply_apply _
  rw [hXeq, hYeq] at h
  exact h

end MatrixBMDrift
