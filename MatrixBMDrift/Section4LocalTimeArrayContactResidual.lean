module
public import MatrixBMDrift.Section4LocalTimeArrayContactLimits

/-! Literal contact-indicator Stieltjes residual of an adjacent gap. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Reflection
namespace MatrixBMDrift

/-- The literal contact indicator integrated against an actual supplied push. -/
def arrayContactPushIntegral {Ω : Type*} {n : ℕ}
    (X R : Time → Ω → HalfArray n) (i j p : Particle n) (T : Time) (ω : Ω) : ℝ :=
  ∫ t in Icc 0 T, (if X t ω i.1 i.2=X t ω j.1 j.2 then (1:ℝ) else 0)
    ∂(localTimeArrayRegulator R p ω).measure

lemma integral_contactIndicator_own (Z : Time → ℝ) (K : StieltjesFunction Time)
    (T : Time) (hK : Continuous K) (hK0 : K 0=0)
    (hOwn : ∀ᵐ t ∂K.measure.restrict (Icc 0 T), Z t=0) :
    (∫ t in Icc 0 T, (if Z t=0 then (1:ℝ) else 0) ∂K.measure)=K T := by
  have he : (fun t => if Z t=0 then (1:ℝ) else 0) =ᵐ[K.measure.restrict (Icc 0 T)] (fun _ => 1) :=
    hOwn.mono fun t ht => by simp [ht]
  rw [integral_congr_ae he,setIntegral_const,stieltjes_real_Icc_of_zero K hK hK0 T,
    smul_eq_mul,mul_one]
lemma integral_contactIndicator_away (Z : Time → ℝ) (K : StieltjesFunction Time)
    (T : Time) (hAway : ∀ᵐ t ∂K.measure.restrict (Icc 0 T), Z t≠0) :
    (∫ t in Icc 0 T, (if Z t=0 then (1:ℝ) else 0) ∂K.measure)=0 := by
  apply integral_eq_zero_of_ae
  exact hAway.mono fun t ht => by simp [ht]

/-- The contact part of the signed Stieltjes variation of the lower gap is
exactly its own lower push, with the original signs and normalizations. -/
theorem IsReflectedHalfArray.lower_contact_signed_push_residual
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b)
    (i j : Particle n) (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) (T : Time)
    (hNoNeighbor : ∀ᵐ ω ∂P,
      ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2=X t ω j.1 j.2}=0 ∧
      ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2=X t ω j.1 j.2}=0) :
    ∀ᵐ ω ∂P,
      arrayContactPushIntegral X L i j i T ω - arrayContactPushIntegral X U i j i T ω -
      arrayContactPushIntegral X L i j j T ω + arrayContactPushIntegral X U i j j T ω =
      L T ω i.1 i.2 := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1,hNoNeighbor] with ω hp hn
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

/-- The contact part of the signed Stieltjes variation of the upper gap is
exactly its own upper push, with the original signs and normalizations. -/
theorem IsReflectedHalfArray.upper_contact_signed_push_residual
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b)
    (i j : Particle n) (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) (T : Time)
    (hNoNeighbor : ∀ᵐ ω ∂P,
      ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2=X t ω j.1 j.2}=0 ∧
      ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2=X t ω j.1 j.2}=0) :
    ∀ᵐ ω ∂P,
      arrayContactPushIntegral X U i j i T ω - arrayContactPushIntegral X L i j i T ω +
      arrayContactPushIntegral X L i j j T ω - arrayContactPushIntegral X U i j j T ω =
      U T ω i.1 i.2 := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1,hNoNeighbor] with ω hp hn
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


/-- Exact contact-indicator finite variation on the original supplied basis.
All neighboring-null inputs have been discharged by the Gibbs induction. -/
theorem IsReflectedHalfArray.gibbs_lower_contact_signed_push_residual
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
    (i j : Particle n) (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) (T : Time) :
    ∀ᵐ ω ∂P,
      arrayContactPushIntegral X L i j i T ω - arrayContactPushIntegral X U i j i T ω -
      arrayContactPushIntegral X L i j j T ω + arrayContactPushIntegral X U i j j T ω =
      L T ω i.1 i.2 := by
  apply hRef.lower_contact_signed_push_residual i j hNeighbor T
  obtain ⟨p,hp,hlt⟩ := lowerNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hlevel : j.1.val < i.1.val := by
    have hh := congrArg Prod.fst hp
    dsimp only at hh
    omega
  simpa only [eq_comm] using hRef.gibbs_regulators_ae_higher_contact_null hn D hI hcoef hzero
    hentrance rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw j i hlevel T
/-- Exact contact-indicator finite variation on the original supplied basis.
All neighboring-null inputs have been discharged by the Gibbs induction. -/
theorem IsReflectedHalfArray.gibbs_upper_contact_signed_push_residual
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
    (i j : Particle n) (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) (T : Time) :
    ∀ᵐ ω ∂P,
      arrayContactPushIntegral X U i j i T ω - arrayContactPushIntegral X L i j i T ω +
      arrayContactPushIntegral X L i j j T ω - arrayContactPushIntegral X U i j j T ω =
      U T ω i.1 i.2 := by
  apply hRef.upper_contact_signed_push_residual i j hNeighbor T
  obtain ⟨p,hp,hlt⟩ := upperNeighbor_particle_exists i (j.1.val,j.2.val) hNeighbor
  have hlevel : j.1.val < i.1.val := by
    have hh := congrArg Prod.fst hp
    dsimp only at hh
    omega
  simpa only [eq_comm] using hRef.gibbs_regulators_ae_higher_contact_null hn D hI hcoef hzero
    hentrance rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw j i hlevel T

end MatrixBMDrift
