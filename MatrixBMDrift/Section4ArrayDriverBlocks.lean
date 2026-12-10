module

public import MatrixBMDrift.Section4InitialAdjacent
public import MatrixBMDrift.MarkovHistory
public import InterlacingDiffusions.Kernel.MultilevelReadoutComposition

/-! The original independent coordinate drivers supply the finite row
blocks used by the causal Gibbs induction. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- The finite row indices used by the induction are exactly the actual
levels of the supplied array. -/
def halfArrayDriverLevelEquiv {n : ℕ} (hn : 0 < n) :
    Fin ((2*n-2)+1) ≃ Level n := finCongr (by omega)

/-- A row driver path from the original reflected array. -/
def halfArrayDriverPath {Ω : Type*} {n : ℕ} (W : Time → Ω → HalfArray n)
    (k : ℕ) (ω : Ω) (t : Time) : HalfArrayRow k := halfArrayRowProcess W k t ω

theorem measurable_halfArrayDriverPath {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (W : Time → Ω → HalfArray n) (hW : ∀ t, Measurable (W t)) (k : ℕ) :
    Measurable (halfArrayDriverPath W k) :=
  Measurable.of_eval fun t => measurable_halfArrayRowProcess W hW k t

/-- Group the independent coordinate paths into the actual finite rows,
retaining independence from the complete original initial array. -/
theorem halfArrayDriverPaths_contract
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X W : Time → Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t))
    (hInd : iIndepFun (fun (j : Particle n) ω t => W t ω j.1 j.2) μ)
    (hInit : IndepFun (X 0) (fun ω t => W t ω) μ) :
    (∀ i : Fin ((2*n-2)+1), Measurable (halfArrayDriverPath W i.val)) ∧
    iIndepFun (fun i : Fin ((2*n-2)+1) => halfArrayDriverPath W i.val) μ ∧
    IndepFun (fun ω =>
      (halfArrayRowProcess X (2*n-2) 0 ω, lowerRowsAt (halfArrayRowProcess X) 0 (2*n-2) ω))
      (fun ω (i : Fin ((2*n-2)+1)) => halfArrayDriverPath W i.val ω) μ := by
  let e := halfArrayDriverLevelEquiv hn
  let J (i : Fin ((2*n-2)+1)) := Fin ((i.val+2)/2)
  let pick (p : Sigma J) : Particle n := ⟨e p.1, p.2⟩
  have hPick : Function.Injective pick := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hi : i = i' := Fin.ext (congrArg (fun p : Particle n => p.1.val) h)
    subst i'
    cases h
    rfl
  let driver (i : Fin ((2*n-2)+1)) (j : J i) (ω : Ω) (t : Time) := W t ω (e i) j
  have hDriver : ∀ i j, AEMeasurable (driver i j) μ := by
    intro i j
    exact (Measurable.of_eval fun t =>
      ((measurable_pi_apply j).comp (measurable_pi_apply (e i))).comp (hW t)).aemeasurable
  have hGrouped := iIndepFun_groupedDriverCoordinates μ driver hDriver (hInd.precomp hPick)
  let read (i : Fin ((2*n-2)+1)) (z : J i → Time → ℝ) (t : Time) (j : J i) := z j t
  have hRead (i : Fin ((2*n-2)+1)) : Measurable (read i) :=
    Measurable.of_eval fun t => Measurable.of_eval fun j =>
      (measurable_pi_apply t).comp (measurable_pi_apply j)
  have hRows := hGrouped.comp read hRead
  have hEq : (fun i ω => read i (fun j => driver i j ω)) =
      fun i : Fin ((2*n-2)+1) => halfArrayDriverPath W i.val := by
    funext i ω t
    exact (halfArrayRowProcess_level W (e i) t ω).symm
  change iIndepFun (fun i ω => read i (fun j => driver i j ω)) μ at hRows
  rw [hEq] at hRows
  let readAll (w : Time → HalfArray n) (i : Fin ((2*n-2)+1)) (t : Time) := halfArrayRow (w t) i.val
  have hReadAll : Measurable readAll := Measurable.of_eval fun i =>
    Measurable.of_eval fun t => (measurable_halfArrayRow i.val).comp (measurable_pi_apply t)
  have hInitial := hInit.comp (measurable_halfArrayToTopRows hn) hReadAll
  have hInitialEq : halfArrayToTopRows hn ∘ X 0 = fun ω =>
      (halfArrayRowProcess X (2*n-2) 0 ω, lowerRowsAt (halfArrayRowProcess X) 0 (2*n-2) ω) :=
    funext fun ω => halfArrayToTopRows_process hn X 0 ω
  rw [hInitialEq] at hInitial
  exact ⟨fun i => measurable_halfArrayDriverPath W hW i.val, hRows, hInitial⟩

/-- The supplied reflecting SDE already contains the driver independence
needed by the finite row-block contract. -/
theorem IsReflectedHalfArray.driverPaths_contract
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : IsReflectedHalfArray μ X W Kplus Kminus a b) :
    (∀ i : Fin ((2*n-2)+1), Measurable (halfArrayDriverPath W i.val)) ∧
    iIndepFun (fun i : Fin ((2*n-2)+1) => halfArrayDriverPath W i.val) μ ∧
    IndepFun (fun ω =>
      (halfArrayRowProcess X (2*n-2) 0 ω, lowerRowsAt (halfArrayRowProcess X) 0 (2*n-2) ω))
      (fun ω (i : Fin ((2*n-2)+1)) => halfArrayDriverPath W i.val ω) μ := by
  obtain ⟨_,hW,_,_,hInd,hInit,_⟩ := h
  exact halfArrayDriverPaths_contract hn μ X W hW hInd hInit

/-- The exact full-array history posterior follows from the reflected
array, its actual causal maps, and the checked adjacent posteriors. -/
theorem finiteGibbs_hasCondDistrib_of_reflected_rowCausalMaps
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ)
    (hRef : IsReflectedHalfArray μ X W Kplus Kminus a b)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : μ.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (t : Time)
    (C : RowCausalMaps μ (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (hNext : ∀ k < 2*n-2,
      HasCondDistrib (halfArrayRowProcess X k t)
        (rowHistory (halfArrayRowProcess X) t (k+1))
        ((finiteGibbsLink D parameter n k).comap
          (fun p : Iic t → HalfArrayRow (k+1) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ) :
    HasCondDistrib (X t) (rowHistory (halfArrayRowProcess X) t (2*n-2))
      ((finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD).comap
        (fun p : Iic t → HalfArrayRow (2*n-2) => halfArrayTopRowEquiv hn (p ⟨t,le_rfl⟩))
        ((halfArrayTopRowEquiv hn).measurable.comp (measurable_pi_apply _))) μ := by
  obtain ⟨_,hW,hX₀,_,hInd,hInit,hAdapt,_⟩ := hRef
  have hX : ∀ s, Measurable (X s) := fun s => (hAdapt s).1.mono
    (sup_le (naturalPast_le W hW s) hX₀.comap_le) le_rfl
  obtain ⟨hMeas,hRows,hInitial⟩ := halfArrayDriverPaths_contract hn μ X W hW hInd hInit
  let : ∀ k, IsMarkovKernel (finiteGibbsLink D parameter n k) :=
    finiteGibbsLink_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  let ν := M.map (halfArrayTopRowEquiv hn).symm
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (halfArrayTopRowEquiv hn).symm.measurable.aemeasurable).mpr inferInstance
  have hProduct := finiteGibbs_initial_link_product hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD μ X hX₀ M hM hLaw
  have hLower := lowerRows_hasCondDistrib_of_gibbs_and_rowCausalMaps μ
    (halfArrayRowProcess X) (measurable_halfArrayRowProcess X hX)
    (finiteGibbsLink D parameter n) t (2*n-2) ν hProduct
    (halfArrayDriverPath W) C (fun i => (hMeas i).aemeasurable) hRows hInitial hNext
  have hFull := halfArray_hasCondDistrib_of_lowerRows_posterior hn μ X hX
    (finiteGibbsLink D parameter n) t hLower
  have hKernel :
      (finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD).comap
        (fun p : Iic t → HalfArrayRow (2*n-2) => halfArrayTopRowEquiv hn (p ⟨t,le_rfl⟩))
        ((halfArrayTopRowEquiv hn).measurable.comp (measurable_pi_apply _)) =
      (halfArrayGibbsKernel hn (finiteGibbsLink D parameter n)).comap
        (fun p : Iic t → HalfArrayRow (2*n-2) => p ⟨t,le_rfl⟩) (measurable_pi_apply _) := by
    ext p s hs
    simp only [finiteGibbsArrayKernel, alternatingHalfArrayKernel, Kernel.comap_apply,
      MeasurableEquiv.symm_apply_apply]
    rfl
  rw [hKernel]
  exact hFull

/-- The literal Gibbs law starts in the strict positive half-array with
all its contact inequalities, independently of later dynamics. -/
theorem finiteGibbs_initial_inHalfArray
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) (X : Time → Ω → HalfArray n) (hX₀ : Measurable (X 0))
    (M : Measure (Row n))
    (hLaw : μ.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M) :
    ∀ᵐ ω ∂μ, InHalfArray (X 0 ω) := by
  have hSet := measurableSet_InHalfArray n
  have hDet := measurable_deterministicGibbs hn D hI hcoef hzero hentrance
    (gibbsRatePrefix parameter n) hrate hr0 hrD
  have hSupport : ∀ᵐ z ∂gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M,
      InHalfArray z := by
    rw [ae_iff]
    change gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M
      {z | InHalfArray z}ᶜ = 0
    rw [gibbsLaw, Measure.bind_apply hSet.compl hDet.aemeasurable]
    have hZero (x : Row n) :
        densityOn (gibbsReference hn x) {z | InHalfArray z}
          (gibbsDensity hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n))
          {z | InHalfArray z}ᶜ = 0 := by
      rw [densityOn]
      apply withDensity_absolutelyContinuous
      rw [Measure.restrict_apply hSet.compl]
      simp
    simp only [hZero, lintegral_zero]
  apply (ae_map_iff hX₀.aemeasurable hSet).mp
  rwa [hLaw]

end MatrixBMDrift
