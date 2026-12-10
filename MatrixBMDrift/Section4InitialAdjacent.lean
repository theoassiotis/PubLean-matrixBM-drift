module

public import MatrixBMDrift.Section4EvenHistoryKernelCompatibility
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! The finite Gibbs starting law supplies the literal adjacent initial
laws on the original array probability space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- Every adjacent pair of the actual starting array has its prescribed
finite Gibbs conditional kernel. Only initial-time measurability is needed. -/
theorem finiteGibbs_initial_adjacent_hasCondDistrib
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (hX₀ : Measurable (X 0))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : μ.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (k : ℕ) (hk : k < 2 * n - 2) :
    HasCondDistrib (halfArrayRowProcess X k 0) (halfArrayRowProcess X (k+1) 0)
      (finiteGibbsLink D parameter n k) μ := by
  let : ∀ k, IsMarkovKernel (finiteGibbsLink D parameter n k) :=
    finiteGibbsLink_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  let ν := M.map (halfArrayTopRowEquiv hn).symm
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (halfArrayTopRowEquiv hn).symm.measurable.aemeasurable).mpr inferInstance
  let R (j : ℕ) (_ : Time) := halfArrayRowProcess X j 0
  have hR : ∀ j t, Measurable (R j t) := fun j _ => (measurable_halfArrayRow j).comp hX₀
  have hInit := finiteGibbs_initial_link_product hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD μ X hX₀ M hM hLaw
  have hAt (j : ℕ) : lowerRowsAt R 0 j = lowerRowsAt (halfArrayRowProcess X) 0 j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (fun ω => (R j 0 ω, lowerRowsAt R 0 j ω)) =
        fun ω => (halfArrayRowProcess X j 0 ω, lowerRowsAt (halfArrayRowProcess X) 0 j ω)
      rw [ih]
  have hInit' : μ.map (fun ω => (R (2*n-2) 0 ω, lowerRowsAt R 0 (2*n-2) ω)) =
      ν ⊗ₘ lowerRowsLink (finiteGibbsLink D parameter n) (2*n-2) := by
    rw [hAt]
    exact hInit
  have hSub := initial_lowerRows_law μ R hR (finiteGibbsLink D parameter n)
    (2*n-2) ν hInit' (k+1) (by omega)
  exact initial_adjacent_hasCondDistrib μ R hR (finiteGibbsLink D parameter n) k hSub

theorem condDistrib_of_reindexed_initial_kernel
    {Ω A B E G : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → E) (Y : Ω → G) (e : E ≃ᵐ A) (g : G ≃ᵐ B)
    (K : Kernel B A) [IsMarkovKernel K]
    (h : HasCondDistrib X Y ((K.map e.symm).comap g g.measurable) μ) :
    HasCondDistrib (e ∘ X) (g ∘ Y) K μ := by
  have h' := (h.comp_left e.measurable).measurableEquiv_comp_right g
  have hK : (((K.map e.symm).comap g g.measurable).map e).comap
      g.symm g.symm.measurable = K := by
    ext y s hs
    simp only [Kernel.comap_apply, Kernel.map_apply _ e.measurable,
      Kernel.map_apply _ e.symm.measurable, g.apply_symm_apply]
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp only [Function.comp_def, e.apply_symm_apply]
    rw [show (fun x : A => x) = id from rfl, Measure.map_id]
  rw [hK] at h'
  exact h'

theorem twoLevelLaw_of_condDistrib_on_chamber
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Row n) (Y : Ω → Row m) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel (Row m) (Row n)) [IsMarkovKernel K]
    (link : Row m → Measure (Row n))
    (hK : ∀ y ∈ positiveChamber m, K y = link y)
    (hUpper : ∀ᵐ ω ∂μ, Y ω ∈ positiveChamber m)
    (h : HasCondDistrib X Y K μ) :
    μ.map (fun ω => (X ω, Y ω)) = twoLevelLaw (μ.map Y) link := by
  have hSupport : ∀ᵐ y ∂μ.map Y, y ∈ positiveChamber m :=
    (ae_map_iff hY.aemeasurable (measurableSet_positiveChamber m)).mpr hUpper
  have hGraph (y : Row m) : ((Kernel.id ×ₖ K).map Prod.swap) y =
      (K y).map (fun x => (x,y)) := by
    ext s hs
    have hxy : Measurable (fun x : Row n => (x,y)) := measurable_id.prodMk measurable_const
    rw [Kernel.map_apply' _ measurable_swap _ hs,
      Kernel.id_prod_apply' _ _ (measurable_swap hs),
      Measure.map_apply hxy hs]
    rfl
  rw [show (fun ω => (X ω, Y ω)) = Prod.swap ∘ (fun ω => (Y ω, X ω)) from rfl,
    ← Measure.map_map measurable_swap (hY.prodMk hX), h.map_eq,
    Measure.compProd_eq_comp_prod, Measure.map_comp _ _ measurable_swap]
  apply Measure.bind_congr_right
  filter_upwards [hSupport] with y hy
  exact (hGraph y).trans (congrArg (fun ξ => ξ.map (fun x => (x,y))) (hK y hy))

/-- The equal-width initial adjacent law in the paper's lower/upper
row coordinates, with its actual upper marginal and literal Gibbs link. -/
theorem finiteGibbs_initial_even_twoLevelLaw
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (hX₀ : Measurable (X 0))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : μ.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (m : ℕ) (hm : m+1 < n)
    (hUpper : ∀ᵐ ω ∂μ, halfArrayRowEquiv (show (2*m+1+2)/2 = m+1 by omega) (halfArrayRowProcess X (2*m+1) 0 ω) ∈ positiveChamber (m+1)) :
    μ.map (fun ω => (halfArrayRowEquiv (halfArrayRow_width_even m) (halfArrayRowProcess X (2*m) 0 ω), halfArrayRowEquiv (show (2*m+1+2)/2 = m+1 by omega) (halfArrayRowProcess X (2*m+1) 0 ω))) =
      twoLevelLaw (μ.map (fun ω => halfArrayRowEquiv (show (2*m+1+2)/2 = m+1 by omega) (halfArrayRowProcess X (2*m+1) 0 ω)))
        (equalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  let K := finiteGibbsSameKernel D parameter n m
  let : IsMarkovKernel K := finiteGibbsSameKernel_isMarkovKernel
    D hI hcoef hzero hentrance parameter hrate hr0 hrD m
  let e := halfArrayRowEquiv (halfArrayRow_width_even m)
  let g := halfArrayRowEquiv (show (2*m+1+2)/2 = m+1 by omega)
  have hRaw := finiteGibbs_initial_adjacent_hasCondDistrib hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD μ X hX₀ M hM hLaw (2*m) (by omega)
  rw [finiteGibbsLink_even] at hRaw
  have hTyped := condDistrib_of_reindexed_initial_kernel
    (halfArrayRowProcess X (2*m) 0) (halfArrayRowProcess X (2*m+1) 0) e g K hRaw
  exact twoLevelLaw_of_condDistrib_on_chamber μ _ _
    (e.measurable.comp ((measurable_halfArrayRow _).comp hX₀))
    (g.measurable.comp ((measurable_halfArrayRow _).comp hX₀)) K _
    (finiteGibbsSameKernel_apply D hI hcoef parameter hrate hr0 hrD m hm) hUpper hTyped

/-- The unequal-width initial adjacent law in the paper's lower/upper
row coordinates, with its actual upper marginal and literal Gibbs link. -/
theorem finiteGibbs_initial_odd_twoLevelLaw
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (hX₀ : Measurable (X 0))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : μ.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (m : ℕ) (hm : m+1 < n)
    (hUpper : ∀ᵐ ω ∂μ, halfArrayRowEquiv (show (2*m+2+2)/2 = m+2 by omega) (halfArrayRowProcess X (2*m+2) 0 ω) ∈ positiveChamber (m+2)) :
    μ.map (fun ω => (halfArrayRowEquiv (halfArrayRow_width_odd m) (halfArrayRowProcess X (2*m+1) 0 ω), halfArrayRowEquiv (show (2*m+2+2)/2 = m+2 by omega) (halfArrayRowProcess X (2*m+2) 0 ω))) =
      twoLevelLaw (μ.map (fun ω => halfArrayRowEquiv (show (2*m+2+2)/2 = m+2 by omega) (halfArrayRowProcess X (2*m+2) 0 ω)))
        (unequalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  let K := finiteGibbsGrowKernel D parameter n m
  let : IsMarkovKernel K := finiteGibbsGrowKernel_isMarkovKernel
    D hI hcoef hzero hentrance parameter hrate hr0 hrD m
  let e := halfArrayRowEquiv (halfArrayRow_width_odd m)
  let g := halfArrayRowEquiv (show (2*m+2+2)/2 = m+2 by omega)
  have hRaw := finiteGibbs_initial_adjacent_hasCondDistrib hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD μ X hX₀ M hM hLaw (2*m+1) (by omega)
  rw [finiteGibbsLink_odd] at hRaw
  have hTyped := condDistrib_of_reindexed_initial_kernel
    (halfArrayRowProcess X (2*m+1) 0) (halfArrayRowProcess X (2*m+2) 0) e g K hRaw
  exact twoLevelLaw_of_condDistrib_on_chamber μ _ _
    (e.measurable.comp ((measurable_halfArrayRow _).comp hX₀))
    (g.measurable.comp ((measurable_halfArrayRow _).comp hX₀)) K _
    (finiteGibbsGrowKernel_apply D hI hcoef parameter hrate hr0 hrD m hm) hUpper hTyped

end MatrixBMDrift
