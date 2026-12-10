module
public import MatrixBMDrift.Section4GeneralUnequalSupplied
public import MatrixBMDrift.Section4GeneralSuppliedBottom

/-! The empty-lower-row case is the genuine supplied autonomous scalar diffusion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- A scalar row with no lower particles is exactly the one-level reflected array. -/
theorem IsReflectedAbove.singletonArray
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Time → Ω → Row 0} {Y W Kplus Kminus : Time → Ω → Row 1} {a b : ℝ → ℝ}
    (h : IsReflectedAbove P X Y W Kplus Kminus a b (fun _ => none) (fun _ => none)) :
    IsReflectedHalfArray P (fun t ω => singletonHalfArray (Y t ω))
      (fun t ω => singletonHalfArray (W t ω))
      (fun t ω => singletonHalfArray (Kplus t ω))
      (fun t ω => singletonHalfArray (Kminus t ω)) a (fun _ => b) := by
  have hlev (k : Level 1) : k = 0 := by
    apply Fin.ext
    have hk := k.isLt
    change k.val < 1 at hk
    omega
  letI : Subsingleton (Level 1) := ⟨fun i j => (hlev i).trans (hlev j).symm⟩
  letI : ∀ k : Level 1, Subsingleton (Fin (rowWidth k)) := fun k => by
    rw [hlev k]
    exact inferInstanceAs (Subsingleton (Fin 1))
  letI : Subsingleton (Particle 1) := ⟨by
    intro i j
    obtain ⟨k,v⟩ := i
    obtain ⟨l,w⟩ := j
    have hkl : k = l := Subsingleton.elim _ _
    subst l
    exact congrArg (Sigma.mk k) (Subsingleton.elim v w)⟩
  obtain ⟨hm,hY0,hB,hInd,hFresh,hAdapt,hGeom,hSum⟩ := h
  let j₀ : Fin (rowWidth (0 : Level 1)) := ⟨0,by decide⟩
  have hread : Measurable (fun v : HalfArray 1 => v 0 j₀) :=
    (measurable_pi_apply j₀).comp (measurable_pi_apply (0 : Level 1))
  have hsingle : Measurable (singletonHalfArray : Row 1 → HalfArray 1) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply 0
  let WA (t : Time) (ω : Ω) := singletonHalfArray (W t ω)
  let YA (t : Time) (ω : Ω) := singletonHalfArray (Y t ω)
  have hPast (t : Time) : naturalPast X t ⊔ naturalPast W t ⊔
      MeasurableSpace.comap (Y 0) inferInstance ≤
      naturalPast WA t ⊔ MeasurableSpace.comap (YA 0) inferInstance := by
    let m := naturalPast WA t ⊔ MeasurableSpace.comap (YA 0) inferInstance
    have hW (s : Time) (hs : s ≤ t) : Measurable[m] (W s) := by
      have hw : Measurable[m] (WA s) := (measurable_naturalPast WA hs).mono le_sup_left le_rfl
      apply Measurable.of_eval
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hread.comp hw
    have hy : Measurable[m] (Y 0) := by
      have hy : Measurable[m] (YA 0) := Measurable.of_comap_le le_sup_right
      apply Measurable.of_eval
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hread.comp hy
    apply sup_le
    · apply sup_le
      · apply iSup_le
        intro s
        exact (Measurable.of_eval (fun i : Fin 0 => Fin.elim0 i) : Measurable[m] (X s.val)).comap_le
      · apply iSup_le
        intro s
        exact (hW s.val s.property).comap_le
    · exact hy.comap_le
  refine ⟨inferInstance,fun t => hsingle.comp (hm t).2,hsingle.comp hY0,?_,?_,?_,?_,?_,?_⟩
  · intro j
    exact hB 0
  · exact iIndepFun.of_subsingleton
  · exact hFresh.comp (hsingle.comp measurable_snd)
      (Measurable.of_eval fun t => hsingle.comp (measurable_pi_apply t))
  · intro t
    exact ⟨hsingle.comp ((hAdapt t).1.mono (hPast t) le_rfl),
      hsingle.comp ((hAdapt t).2.1.mono (hPast t) le_rfl),
      hsingle.comp ((hAdapt t).2.2.mono (hPast t) le_rfl)⟩
  · filter_upwards [hGeom] with ω hω
    refine ⟨?_,?_,?_⟩
    · intro t
      constructor
      · intro k
        have hk : k = 0 := Subsingleton.elim _ _
        subst k
        exact ⟨fun _ => (hω.2.1 t).1 0,fun i j hij => (hij.ne (Subsingleton.elim i j)).elim⟩
      · intro j
        have hk : j.1 = 0 := Subsingleton.elim _ _
        simp [lowerNeighbor,upperNeighbor,hk]
    · exact continuous_pi fun _ => continuous_pi fun _ => (continuous_apply 0).comp hω.1
    · intro j
      have hk : j.1 = 0 := Subsingleton.elim _ _
      simpa only [IsRegulator,lowerNeighbor,upperNeighbor,hk,ite_true,Option.map_none,
        singletonHalfArray] using ⟨(hω.2.2 0).2.2.1,(hω.2.2 0).2.2.2⟩
  · intro j t
    exact hSum 0 t

private theorem probability_row_zero_eq_dirac (ν : Measure (Row 0)) [IsProbabilityMeasure ν] :
    ν = Measure.dirac (0 : Row 0) := by
  have he : (fun _ : Row 0 => (0 : Row 0)) = id := funext fun _ => Subsingleton.elim _ _
  calc
    ν = ν.map id := Measure.map_id.symm
    _ = ν.map (fun _ : Row 0 => (0 : Row 0)) := congrArg (Measure.map · ν) he.symm
    _ = _ := by rw [Measure.map_const,measure_univ,one_smul]

/-- The empty fibre is the genuine unit probability on the empty row. -/
theorem commonTwoLevelAssumptions.unequalLevelLink_zero
    {D : DiffusionFamily} {rate : Row 0} {θ : ℝ} {dualP : Time → ℝ → ℝ → ℝ}
    (h : commonTwoLevelAssumptions D rate θ dualP) {y : Row 1}
    (hy : y ∈ positiveChamber 1) : unequalLevelLink D rate θ y = Measure.dirac (0 : Row 0) := by
  letI := unequalLevelLink_isProbabilityMeasure h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 hy
  exact probability_row_zero_eq_dirac _

theorem proposition412_general_zero {Ω : Type*} [MeasurableSpace Ω] :
    proposition412Statement 0 (Ω := Ω) := by
  intro D rate θ dualP h M P X Y W Kplus Kminus L hM hMs hX hAut hDensity hInit hReflected
  letI := hM
  letI := hAut.1
  letI : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hl : (fun i : Fin 1 => if h : 0 < i.val then some (⟨i.val-1,by omega⟩ : Fin 0) else none) =
      (fun _ => none) := by funext i; have hi := i.isLt; simp [show i.val = 0 by omega]
  have hu : (fun i : Fin 1 => if h : i.val < 0 then some (⟨i.val,h⟩ : Fin 0) else none) =
      (fun _ => none) := by funext i; simp
  have hRef : IsReflectedAbove P X Y W Kplus Kminus D.a
      (wideDrift D.a D.b (D.eigenfunction θ)) (fun _ => none) (fun _ => none) := by
    simpa only [hl,hu] using hReflected
  let YA (t : Time) (ω : Ω) := singletonHalfArray (Y t ω)
  let WA (t : Time) (ω : Ω) := singletonHalfArray (W t ω)
  let LA (t : Time) (ω : Ω) := singletonHalfArray (Kplus t ω)
  let UA (t : Time) (ω : Ω) := singletonHalfArray (Kminus t ω)
  let parameter : ℕ → ℝ := fun _ => θ
  have hSA : IsReflectedHalfArray P YA WA LA UA D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter 1)) := by
    have hs := hRef.singletonArray
    convert hs using 1
    funext k z
    have hk : k.val = 0 := by have := k.isLt; change k.val < 1 at this; omega
    simp [levelDrift,hk,gibbsRatePrefix,parameter]
  obtain ⟨hMarkov,hDen⟩ := section4General_supplied_bottom_row_law zero_lt_one D h.1 h.2.1
    h.2.2.2.1 parameter h.2.2.2.2.1.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 hSA
  have hRead : section4Row YA 0 (halfArrayRow_width_even 0) = Y := by
    funext t ω i
    rw [section4Row_apply YA (by decide)]
    change Y t ω 0 = Y t ω i
    rw [Subsingleton.elim i 0]
  rw [hRead] at hMarkov
  have hRate : gibbsRatePrefix parameter 1 = appendParameter rate θ := by
    funext i
    simp [gibbsRatePrefix,parameter,appendParameter]
  rw [hRate] at hDen
  let x₀ : interiorStrictChamber (Ioi 0) 1 :=
    ⟨fun _ => 1,fun i j hij => (hij.ne (Subsingleton.elim _ _)).elim,fun _ => zero_lt_one⟩
  let y₀ : interiorStrictChamber (Ioi 0) 0 :=
    ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hTop := (generalUnequal_initial_condDistrib h P M hMs (X 0) (Y 0)
    (hRef.1 0).1 (hMarkov.2.1 0) hInit x₀ y₀).1
  have hPos : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ positiveChamber 1 := by
    filter_upwards [hRef.2.2.2.2.2.2.1] with ω hω t
    exact ⟨(hω.2.1 t).1,fun i j hij => (hij.ne (Subsingleton.elim _ _)).elim⟩
  refine ⟨section4ScalarRowSemigroup (D.transitions θ),hDen,hMarkov,hTop,hPos,?_⟩
  intro T
  have hMap := hMarkov.map_eq_bind_initial T
  rw [hTop] at hMap
  rw [← hMap]
  let join : Row 1 → Row 0 × Row 1 := fun y => (0,y)
  have hj : Measurable join := measurable_const.prodMk measurable_id
  have hPair : P.map (fun ω => (X T ω,Y T ω)) = (P.map (Y T)).map join := by
    rw [Measure.map_map hj (hMarkov.2.1 T)]
    congr 1
    funext ω
    exact Prod.ext (Subsingleton.elim _ _) rfl
  rw [hPair,twoLevelLaw]
  symm
  calc
    _ = (P.map (Y T)).bind (fun y => Measure.dirac (join y)) := by
      apply Measure.bind_congr_right
      have hSupp : ∀ᵐ y ∂P.map (Y T), y ∈ positiveChamber 1 :=
        (ae_map_iff (hMarkov.2.1 T).aemeasurable (measurableSet_positiveChamber 1)).mpr
          (hPos.mono fun _ hh => hh T)
      filter_upwards [hSupp] with y hy
      rw [h.unequalLevelLink_zero hy]
      exact Measure.map_dirac' (show Measurable (fun x : Row 0 => (x,y)) from
        measurable_id.prodMk measurable_const) 0
    _ = _ := Measure.bind_dirac_eq_map _ hj

 
theorem proposition412_general (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
    proposition412Statement n (Ω := Ω) := by
  cases n with
  | zero => exact proposition412_general_zero
  | succ n => exact proposition412_general_succ n

end MatrixBMDrift
