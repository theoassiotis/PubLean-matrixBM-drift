module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaSideIto

/-! Simultaneous-time contact identities for the literal original regulators.
Integer horizons remove exceptional events before arbitrary times are used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Reflection
namespace MatrixBMDrift

theorem ae_contact_measure_null_all_times_of_nat
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Ω → StieltjesFunction Time) (A : Ω → Set Time)
    (hA : ∀ᵐ ω ∂P, MeasurableSet (A ω))
    (hnull : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ((K ω).measure.restrict (Icc 0 (n:Time))) (A ω)=0) :
    ∀ᵐ ω ∂P, ∀ T : Time, ((K ω).measure.restrict (Icc 0 T)) (A ω)=0 := by
  filter_upwards [hA,ae_all_iff.mpr hnull] with ω ha hn T
  obtain ⟨n,hnT⟩ := exists_nat_ge (T:ℝ)
  rw [Measure.restrict_apply ha]
  have hh := hn n
  rw [Measure.restrict_apply ha] at hh
  apply measure_mono_null _ hh
  intro t ht
  exact ⟨ht.1,ht.2.1,ht.2.2.trans (by exact_mod_cast hnT)⟩

theorem IsReflectedHalfArray.gibbs_regulators_ae_higher_contact_null_all_times
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W L U : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (j k : Particle n) (hjk : j.1.val < k.1.val) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 ∧
      ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 := by
  have hA : ∀ᵐ ω ∂P, MeasurableSet {t | X t ω j.1 j.2=X t ω k.1 k.2} := by
    filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
    exact measurableSet_eq_fun
      (((continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1)).measurable)
      (((continuous_apply k.2).comp ((continuous_apply k.1).comp hp.2.1)).measurable)
  have hN (n : ℕ) := hRef.gibbs_regulators_ae_higher_contact_null hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw j k hjk (n:Time)
  have hL := ae_contact_measure_null_all_times_of_nat P (localTimeArrayRegulator L j) _ hA
    (fun n => (hN n).mono (fun _ h => h.1))
  have hU := ae_contact_measure_null_all_times_of_nat P (localTimeArrayRegulator U j) _ hA
    (fun n => (hN n).mono (fun _ h => h.2))
  filter_upwards [hL,hU] with ω hl hu T
  exact ⟨hl T,hu T⟩

theorem IsReflectedHalfArray.lower_contact_signed_push_residual_all_times
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b)
    (i j : Particle n) (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val))
    (hNoNeighbor : ∀ᵐ ω ∂P, ∀ T : Time,
      ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2=X t ω j.1 j.2}=0 ∧
      ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2=X t ω j.1 j.2}=0) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      arrayContactPushIntegral X L i j i T ω - arrayContactPushIntegral X U i j i T ω -
      arrayContactPushIntegral X L i j j T ω + arrayContactPushIntegral X U i j j T ω =
      L T ω i.1 i.2 := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1,hNoNeighbor] with ω hp hN T
  have hn := hN T
  let D := fun t => X t ω i.1 i.2-X t ω j.1 j.2
  have hL := (hp.2.2 i).1.stieltjes_ae_wall
    ((continuous_apply i.2).comp ((continuous_apply i.1).comp hp.2.1))
    (fun wall hw => by
      obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
      exact (continuous_arrayAt v.1 v.2).comp hp.2.1)
    (localTimeArrayRegulator L i ω)
    (localTimeArrayRegulator_apply L i ω (hp.2.2 i).1.2.1 (hp.2.2 i).1.2.2.1)
  have hU := (hp.2.2 i).2.stieltjes_ae_wall
    ((continuous_apply i.2).comp ((continuous_apply i.1).comp hp.2.1))
    (fun wall hw => by
      obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
      exact (continuous_arrayAt v.1 v.2).comp hp.2.1)
    (localTimeArrayRegulator U i ω)
    (localTimeArrayRegulator_apply U i ω (hp.2.2 i).2.2.1 (hp.2.2 i).2.2.2.1)
  have hOwn : ∀ᵐ t ∂(localTimeArrayRegulator L i ω).measure.restrict (Icc 0 T), D t=0 := by
    filter_upwards [ae_restrict_of_ae hL] with t ht
    obtain ⟨wall,hw,he⟩ := ht
    simp only [hNeighbor,Option.map_some,Option.mem_some_iff] at hw
    subst wall
    simpa only [D,arrayAt_particle,sub_eq_zero] using he
  have hAway : ∀ᵐ t ∂(localTimeArrayRegulator U i ω).measure.restrict (Icc 0 T), D t≠0 := by
    filter_upwards [ae_restrict_of_ae hU] with t ht
    obtain ⟨wall,hw,he⟩ := ht
    obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
    change X t ω i.1 i.2-X t ω j.1 j.2 ≠ 0
    rw [sub_ne_zero]
    intro hj
    have hlt := halfArray_lowerNeighbor_lt_upperNeighbor (hp.1 t) i
      (show (j.1.val,j.2.val) ∈ lowerNeighbor i by simp [hNeighbor]) hv
    dsimp only at he
    rw [arrayAt_particle,← he,hj] at hlt
    exact (lt_irrefl _) hlt
  have hcont : Continuous (localTimeArrayRegulator L i ω) := by
    have he : (localTimeArrayRegulator L i ω : Time → ℝ)=(fun t => L t ω i.1 i.2) :=
      funext (localTimeArrayRegulator_apply L i ω (hp.2.2 i).1.2.1 (hp.2.2 i).1.2.2.1)
    rw [he]
    exact (hp.2.2 i).1.2.1
  have hz : localTimeArrayRegulator L i ω 0=0 :=
    (localTimeArrayRegulator_apply L i ω (hp.2.2 i).1.2.1 (hp.2.2 i).1.2.2.1 0).trans (hp.2.2 i).1.1
  have ho := integral_contactIndicator_own D (localTimeArrayRegulator L i ω) T hcont hz hOwn
  have hu := integral_contactIndicator_away D (localTimeArrayRegulator U i ω) T hAway
  have hjL := integral_contactIndicator_away D (localTimeArrayRegulator L j ω) T
    (by simpa only [D,sub_ne_zero] using ae_iff.mpr (by simpa only [not_not] using hn.1))
  have hjU := integral_contactIndicator_away D (localTimeArrayRegulator U j ω) T
    (by simpa only [D,sub_ne_zero] using ae_iff.mpr (by simpa only [not_not] using hn.2))
  have ho' : arrayContactPushIntegral X L i j i T ω = localTimeArrayRegulator L i ω T := by
    simpa only [arrayContactPushIntegral,D,sub_eq_zero] using ho
  have hu' : arrayContactPushIntegral X U i j i T ω = 0 := by
    simpa only [arrayContactPushIntegral,D,sub_eq_zero] using hu
  have hjL' : arrayContactPushIntegral X L i j j T ω = 0 := by
    simpa only [arrayContactPushIntegral,D,sub_eq_zero] using hjL
  have hjU' : arrayContactPushIntegral X U i j j T ω = 0 := by
    simpa only [arrayContactPushIntegral,D,sub_eq_zero] using hjU
  rw [ho',hu',hjL',hjU',sub_zero,sub_zero,add_zero]
  exact localTimeArrayRegulator_apply L i ω (hp.2.2 i).1.2.1 (hp.2.2 i).1.2.2.1 T

theorem IsReflectedHalfArray.upper_contact_signed_push_residual_all_times
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b)
    (i j : Particle n) (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val))
    (hNoNeighbor : ∀ᵐ ω ∂P, ∀ T : Time,
      ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2=X t ω j.1 j.2}=0 ∧
      ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2=X t ω j.1 j.2}=0) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      arrayContactPushIntegral X U i j i T ω - arrayContactPushIntegral X L i j i T ω +
      arrayContactPushIntegral X L i j j T ω - arrayContactPushIntegral X U i j j T ω =
      U T ω i.1 i.2 := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1,hNoNeighbor] with ω hp hN T
  have hn := hN T
  let D := fun t => X t ω i.1 i.2-X t ω j.1 j.2
  have hL := (hp.2.2 i).2.stieltjes_ae_wall
    ((continuous_apply i.2).comp ((continuous_apply i.1).comp hp.2.1))
    (fun wall hw => by
      obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
      exact (continuous_arrayAt v.1 v.2).comp hp.2.1)
    (localTimeArrayRegulator U i ω)
    (localTimeArrayRegulator_apply U i ω (hp.2.2 i).2.2.1 (hp.2.2 i).2.2.2.1)
  have hU := (hp.2.2 i).1.stieltjes_ae_wall
    ((continuous_apply i.2).comp ((continuous_apply i.1).comp hp.2.1))
    (fun wall hw => by
      obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
      exact (continuous_arrayAt v.1 v.2).comp hp.2.1)
    (localTimeArrayRegulator L i ω)
    (localTimeArrayRegulator_apply L i ω (hp.2.2 i).1.2.1 (hp.2.2 i).1.2.2.1)
  have hOwn : ∀ᵐ t ∂(localTimeArrayRegulator U i ω).measure.restrict (Icc 0 T), D t=0 := by
    filter_upwards [ae_restrict_of_ae hL] with t ht
    obtain ⟨wall,hw,he⟩ := ht
    simp only [hNeighbor,Option.map_some,Option.mem_some_iff] at hw
    subst wall
    simpa only [D,arrayAt_particle,sub_eq_zero] using he
  have hAway : ∀ᵐ t ∂(localTimeArrayRegulator L i ω).measure.restrict (Icc 0 T), D t≠0 := by
    filter_upwards [ae_restrict_of_ae hU] with t ht
    obtain ⟨wall,hw,he⟩ := ht
    obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
    change X t ω i.1 i.2-X t ω j.1 j.2 ≠ 0
    rw [sub_ne_zero]
    intro hj
    have hlt := halfArray_lowerNeighbor_lt_upperNeighbor (hp.1 t) i
      hv (show (j.1.val,j.2.val) ∈ upperNeighbor i by simp [hNeighbor])
    dsimp only at he
    rw [arrayAt_particle,← he,hj] at hlt
    exact (lt_irrefl _) hlt
  have hcont : Continuous (localTimeArrayRegulator U i ω) := by
    have he : (localTimeArrayRegulator U i ω : Time → ℝ)=(fun t => U t ω i.1 i.2) :=
      funext (localTimeArrayRegulator_apply U i ω (hp.2.2 i).2.2.1 (hp.2.2 i).2.2.2.1)
    rw [he]
    exact (hp.2.2 i).2.2.1
  have hz : localTimeArrayRegulator U i ω 0=0 :=
    (localTimeArrayRegulator_apply U i ω (hp.2.2 i).2.2.1 (hp.2.2 i).2.2.2.1 0).trans (hp.2.2 i).2.1
  have ho := integral_contactIndicator_own D (localTimeArrayRegulator U i ω) T hcont hz hOwn
  have hu := integral_contactIndicator_away D (localTimeArrayRegulator L i ω) T hAway
  have hjL := integral_contactIndicator_away D (localTimeArrayRegulator L j ω) T
    (by simpa only [D,sub_ne_zero] using ae_iff.mpr (by simpa only [not_not] using hn.1))
  have hjU := integral_contactIndicator_away D (localTimeArrayRegulator U j ω) T
    (by simpa only [D,sub_ne_zero] using ae_iff.mpr (by simpa only [not_not] using hn.2))
  have ho' : arrayContactPushIntegral X U i j i T ω = localTimeArrayRegulator U i ω T := by
    simpa only [arrayContactPushIntegral,D,sub_eq_zero] using ho
  have hu' : arrayContactPushIntegral X L i j i T ω = 0 := by
    simpa only [arrayContactPushIntegral,D,sub_eq_zero] using hu
  have hjL' : arrayContactPushIntegral X L i j j T ω = 0 := by
    simpa only [arrayContactPushIntegral,D,sub_eq_zero] using hjL
  have hjU' : arrayContactPushIntegral X U i j j T ω = 0 := by
    simpa only [arrayContactPushIntegral,D,sub_eq_zero] using hjU
  rw [ho',hu',hjL',hjU',sub_zero,add_zero,sub_zero]
  exact localTimeArrayRegulator_apply U i ω (hp.2.2 i).2.2.1 (hp.2.2 i).2.2.2.1 T


theorem IsReflectedHalfArray.gibbs_lower_contact_signed_push_residual_all_times
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W L U : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (i j : Particle n) (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      arrayContactPushIntegral X L i j i T ω - arrayContactPushIntegral X U i j i T ω -
      arrayContactPushIntegral X L i j j T ω + arrayContactPushIntegral X U i j j T ω = L T ω i.1 i.2 := by
  apply hRef.lower_contact_signed_push_residual_all_times i j hNeighbor
  obtain ⟨p,hp,hlt⟩ := lowerNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hlevel : j.1.val < i.1.val := by
    have hh := congrArg Prod.fst hp
    dsimp only at hh
    omega
  simpa only [eq_comm] using hRef.gibbs_regulators_ae_higher_contact_null_all_times hn D hI hcoef hzero
    hentrance rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw j i hlevel

theorem IsReflectedHalfArray.gibbs_upper_contact_signed_push_residual_all_times
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W L U : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (i j : Particle n) (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      arrayContactPushIntegral X U i j i T ω - arrayContactPushIntegral X L i j i T ω +
      arrayContactPushIntegral X L i j j T ω - arrayContactPushIntegral X U i j j T ω = U T ω i.1 i.2 := by
  apply hRef.upper_contact_signed_push_residual_all_times i j hNeighbor
  obtain ⟨p,hp,hlt⟩ := upperNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hlevel : j.1.val < i.1.val := by
    have hh := congrArg Prod.fst hp
    dsimp only at hh
    omega
  simpa only [eq_comm] using hRef.gibbs_regulators_ae_higher_contact_null_all_times hn D hI hcoef hzero
    hentrance rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw j i hlevel

end MatrixBMDrift
