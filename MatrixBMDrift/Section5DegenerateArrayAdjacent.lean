module

public import MatrixBMDrift.Section5DegenerateArrayRecords
public import MatrixBMDrift.Section4BesqSuppliedAdjacent

/-! Both actual adjacent equations of the supplied unperturbed array
satisfy the linked pair-law contracts. The sole induction input is the
prescribed lower-row natural Markov law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel
namespace MatrixBMDrift

/-- The native equal-width pair law from the supplied physical equation. -/
theorem degenerateArray_supplied_even_pair_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0) = degenerateArrayGibbsLaw R hE hn M)
    (m : ℕ) (hm : m+1 < n)
    (hLower : HasMarkovLaw P (section4Row X (2*m) (halfArrayRow_width_even m))
      (degenerateArrayPrimalSemigroup R hE m)) :
    Nonempty (DegenerateEqualArrayPairLaw R hE P m
      (section4Row X (2*m) (halfArrayRow_width_even m))
      (section4Row X (2*m+1) (halfArrayRow_width_odd m))) := by
  let low := section4Row X (2*m) (halfArrayRow_width_even m)
  let up := section4Row X (2*m+1) (halfArrayRow_width_odd m)
  let driver := section4Row W (2*m+1) (halfArrayRow_width_odd m)
  let pushesL := section4Row Kplus (2*m+1) (halfArrayRow_width_odd m)
  let pushesU := section4Row Kminus (2*m+1) (halfArrayRow_width_odd m)
  have hK : (2*m+1) < 2*n-1 := by omega
  have hL : (2*m) < 2*n-1 := by omega
  let w := InterlacingWallIndices.equal (m+1)
  have hR := hRef
  obtain ⟨_,hW,hX₀,_,hDriverInd,_,hAdapt,hGeom,_⟩ := hR
  have hXm (t : Time) : Measurable (X t) := (hAdapt t).1.mono
    (sup_le (naturalPast_le W hW t) hX₀.comap_le) le_rfl
  have hLo : ∀ᵐ ω ∂P, Continuous (fun t => low t ω) ∧
      ∀ t, low t ω ∈ positiveChamber (m+1) :=
    hGeom.mono fun ω h => ⟨continuous_section4Row X hL _ ω h.2.1,
      fun t => (section4_equal_geometry X hm t ω (h.1 t)).1⟩
  have hUp0 : ∀ᵐ ω ∂P, up 0 ω ∈ positiveChamber (m+1) :=
    hGeom.mono fun ω h => (section4_equal_geometry X hm 0 ω (h.1 0)).2.1
  let M₀ := P.map (up 0)
  letI : IsProbabilityMeasure M₀ := (Measure.isProbabilityMeasure_map_iff
    (measurable_section4Row X _ (hXm 0)).aemeasurable).mpr inferInstance
  have hM₀ : M₀ (positiveChamber (m+1))ᶜ = 0 := by
    have hAE : ∀ᵐ y ∂M₀, y ∈ positiveChamber (m+1) :=
      (ae_map_iff (measurable_section4Row X _ (hXm 0)).aemeasurable
        (measurableSet_positiveChamber (m+1))).mpr hUp0
    exact ae_iff.mp hAE
  have hInitial := degenerateArray_initial_adjacent_hasCondDistrib hn R hE P X hX₀ M hLaw (2*m) (by omega)
  rw [degenerateArrayNativeLink,degenerateArray_alternatingLink_even] at hInitial
  letI := degenerateArraySameLink_markov R hE m
  have hCond := condDistrib_of_reindexed_initial_kernel _ _
    (halfArrayRowEquiv (halfArrayRow_width_even m)) (halfArrayRowEquiv (halfArrayRow_width_odd m))
    (degenerateArraySameLink a b m) hInitial
  have hInit : P.map (fun ω => (low 0 ω,up 0 ω)) = twoLevelLaw M₀ (degenerateArraySameLink a b m) :=
    twoLevelLaw_of_condDistrib_on_chamber P (low 0) (up 0)
      (measurable_section4Row X _ (hXm 0)) (measurable_section4Row X _ (hXm 0))
      (degenerateArraySameLink a b m) (degenerateArraySameLink a b m)
      (fun _ _ => rfl) hUp0 hCond
  let C := degenerateArray_rowCausalMaps hn R hYW hYWD hRef
  obtain ⟨hAut,hFresh₀⟩ := degenerateArray_adjacent_autonomy_reindexed hn R hE
    P X W Kplus Kminus hRef M hLaw C (2*m) (by omega)
    (halfArrayRowEquiv (halfArrayRow_width_even m)) (halfArrayRowEquiv (halfArrayRow_width_odd m))
    (degenerateArrayPrimalSemigroup R hE m) hLower
  have hFresh : IndepFun (fun ω => ((fun t => low t ω),up 0 ω)) (fun ω t => driver t ω) P :=
    hFresh₀.symm.comp measurable_swap measurable_id
  have hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, w.lower i = some j → low t ω j ≤ up t ω i) ∧
      (∀ i j, w.upper i = some j → up t ω i ≤ low t ω j) :=
    hGeom.mono fun ω h t => (section4_equal_geometry X hm t ω (h.1 t)).2.2
  have hPush := hGeom.mono fun ω h => section4_equal_regulators X Kplus Kminus hm ω h.2.2
  have hDrift : degenerateArrayDrift a b ⟨(2*m+1),hK⟩ = (fun z => deriv a z-b z) := by
    funext z
    simp [degenerateArrayDrift,show (2*m+1)%2≠0 by omega]
  obtain ⟨V,hV,hRead,hSDER⟩ := section4Row_canonical_of_supplied hRef hK hL
    (halfArrayRow_width_odd m) (halfArrayRow_width_even m) hDrift w R.dual hBounds hPush
  exact degenerateEqualArrayPairLaw_of_record R hE hYW hYWD M₀ hM₀ P
    low up driver pushesL pushesU hLo hAut hInit
    (fun t => measurable_section4Row X _ (hXm t))
    (fun t => measurable_section4Row X _ (hXm t))
    (section4Row_driver_indep hDriverInd hK (halfArrayRow_width_odd m)) hFresh hBounds V hV hRead hSDER

/-- The native unequal-width pair law from the supplied physical equation. -/
theorem degenerateArray_supplied_odd_pair_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0) = degenerateArrayGibbsLaw R hE hn M)
    (m : ℕ) (hm : m+1 < n)
    (hLower : HasMarkovLaw P (section4Row X (2*m+1) (halfArrayRow_width_odd m))
      (degenerateArrayDualSemigroup R hE m)) :
    Nonempty (DegenerateUnequalArrayPairLaw R hE P m
      (section4Row X (2*m+1) (halfArrayRow_width_odd m))
      (section4Row X (2*m+2) (halfArrayRow_width_even (m+1)))) := by
  let low := section4Row X (2*m+1) (halfArrayRow_width_odd m)
  let up := section4Row X (2*m+2) (halfArrayRow_width_even (m+1))
  let driver := section4Row W (2*m+2) (halfArrayRow_width_even (m+1))
  let pushesL := section4Row Kplus (2*m+2) (halfArrayRow_width_even (m+1))
  let pushesU := section4Row Kminus (2*m+2) (halfArrayRow_width_even (m+1))
  have hK : (2*m+2) < 2*n-1 := by omega
  have hL : (2*m+1) < 2*n-1 := by omega
  let w := InterlacingWallIndices.unequal (m+1)
  have hR := hRef
  obtain ⟨_,hW,hX₀,_,hDriverInd,_,hAdapt,hGeom,_⟩ := hR
  have hXm (t : Time) : Measurable (X t) := (hAdapt t).1.mono
    (sup_le (naturalPast_le W hW t) hX₀.comap_le) le_rfl
  have hLo : ∀ᵐ ω ∂P, Continuous (fun t => low t ω) ∧
      ∀ t, low t ω ∈ positiveChamber (m+1) :=
    hGeom.mono fun ω h => ⟨continuous_section4Row X hL _ ω h.2.1,
      fun t => (section4_unequal_geometry X hm t ω (h.1 t)).1⟩
  have hUp0 : ∀ᵐ ω ∂P, up 0 ω ∈ positiveChamber (m+2) :=
    hGeom.mono fun ω h => (section4_unequal_geometry X hm 0 ω (h.1 0)).2.1
  let M₀ := P.map (up 0)
  letI : IsProbabilityMeasure M₀ := (Measure.isProbabilityMeasure_map_iff
    (measurable_section4Row X _ (hXm 0)).aemeasurable).mpr inferInstance
  have hM₀ : M₀ (positiveChamber (m+2))ᶜ = 0 := by
    have hAE : ∀ᵐ y ∂M₀, y ∈ positiveChamber (m+2) :=
      (ae_map_iff (measurable_section4Row X _ (hXm 0)).aemeasurable
        (measurableSet_positiveChamber (m+2))).mpr hUp0
    exact ae_iff.mp hAE
  have hInitial := degenerateArray_initial_adjacent_hasCondDistrib hn R hE P X hX₀ M hLaw (2*m+1) (by omega)
  rw [degenerateArrayNativeLink,degenerateArray_alternatingLink_odd] at hInitial
  letI := degenerateArrayGrowLink_markov R hE m
  have hCond := condDistrib_of_reindexed_initial_kernel _ _
    (halfArrayRowEquiv (halfArrayRow_width_odd m)) (halfArrayRowEquiv (halfArrayRow_width_even (m+1)))
    (degenerateArrayGrowLink a b m) hInitial
  have hInit : P.map (fun ω => (low 0 ω,up 0 ω)) = twoLevelLaw M₀ (degenerateArrayGrowLink a b m) :=
    twoLevelLaw_of_condDistrib_on_chamber P (low 0) (up 0)
      (measurable_section4Row X _ (hXm 0)) (measurable_section4Row X _ (hXm 0))
      (degenerateArrayGrowLink a b m) (degenerateArrayGrowLink a b m)
      (fun _ _ => rfl) hUp0 hCond
  let C := degenerateArray_rowCausalMaps hn R hYW hYWD hRef
  obtain ⟨hAut,hFresh₀⟩ := degenerateArray_adjacent_autonomy_reindexed hn R hE
    P X W Kplus Kminus hRef M hLaw C (2*m+1) (by omega)
    (halfArrayRowEquiv (halfArrayRow_width_odd m)) (halfArrayRowEquiv (halfArrayRow_width_even (m+1)))
    (degenerateArrayDualSemigroup R hE m) hLower
  have hFresh : IndepFun (fun ω => ((fun t => low t ω),up 0 ω)) (fun ω t => driver t ω) P :=
    hFresh₀.symm.comp measurable_swap measurable_id
  have hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, w.lower i = some j → low t ω j ≤ up t ω i) ∧
      (∀ i j, w.upper i = some j → up t ω i ≤ low t ω j) :=
    hGeom.mono fun ω h t => (section4_unequal_geometry X hm t ω (h.1 t)).2.2
  have hPush := hGeom.mono fun ω h => section4_unequal_regulators X Kplus Kminus hm ω h.2.2
  have hDrift : degenerateArrayDrift a b ⟨(2*m+2),hK⟩ = b := by
    funext z
    simp [degenerateArrayDrift,show (2*m+2)%2=0 by omega]
  obtain ⟨V,hV,hRead,hSDER⟩ := section4Row_canonical_of_supplied hRef hK hL
    (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m) hDrift w R hBounds hPush
  exact degenerateUnequalArrayPairLaw_of_record R hE hYW hYWD M₀ hM₀ P
    low up driver pushesL pushesU hLo hAut hInit
    (fun t => measurable_section4Row X _ (hXm t))
    (fun t => measurable_section4Row X _ (hXm t))
    (section4Row_driver_indep hDriverInd hK (halfArrayRow_width_even (m+1))) hFresh hBounds V hV hRead hSDER

end MatrixBMDrift
