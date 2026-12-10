module
public import MatrixBMDrift.Section4LocalTimeArrayContactAvoidance
public import MatrixBMDrift.Section4LocalTimeArrayContactGeometry

/-! Actual neighboring-regulator contact-null induction over literal levels.
The highest receiving particle may lie in the top row. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Both regulators at a lower particle avoid its contact with every higher
particle. This is proved from Gibbs marginals and the supplied equations,
without any receiving regulator-null hypothesis. -/
theorem IsReflectedHalfArray.regulators_ae_higher_contact_null
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    {X W L U : Time → Ω → HalfArray n} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U D.a b)
    (ha : ContinuousOn D.a (Ioi 0)) (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (ha0 : ∀ z > 0, 0 ≤ D.a z)
    (M : Time → Measure (Row n)) (hM : ∀ t, IsProbabilityMeasure (M t))
    (hLaw : ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (j k : Particle n) (hjk : j.1.val < k.1.val) (T : Time) :
    ∀ᵐ ω ∂P,
      ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 ∧
      ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
        {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 := by
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  have htop (p : Particle n) : p.1.val ≤ (topLevel hn).val := by
    have hp := p.1.isLt
    dsimp only [topLevel]
    omega
  have hInd : ∀ r : ℕ, ∀ j : Particle n, j.1.val=r → ∀ k : Particle n,
      j.1.val < k.1.val → ∀ T : Time, ∀ᵐ ω ∂P,
        ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
          {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 ∧
        ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
          {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro j he k hjk T
      have hj : j.1.val < (topLevel hn).val := hjk.trans_le (htop k)
      have hL : ∀ᵐ ω ∂P,
          ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
            {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 := by
        cases hN : lowerNeighbor j with
        | none =>
          filter_upwards [hRef.lower_regulator_eq_zero_of_noNeighbor j hN] with ω hω
          simp [hω]
        | some v =>
          obtain ⟨i,hv,hijlevel⟩ := lowerNeighbor_particle_exists j v hN
          have hi := hijlevel.trans hj
          have hij : i ≠ j := by intro h; subst i; exact (lt_irrefl _) hijlevel
          have hrest : ¬(k=i ∨ k=j) := by
            rintro (h|h)
            · subst k; omega
            · subst k; exact (lt_irrefl _) hjk
          apply hRef.lower_regulator_ae_third_contact_null hn D hI hcoef hzero hentrance
            rate hrate hr0 hrD ha hb ha0 M hM hLaw i j hij hi hj (hv ▸ hN)
            (fun t _ => gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance
              rate hrate hr0 hrD X hXm M hLaw j i hij.symm hj t) _ ⟨k,hrest⟩ T
          intro s
          have hh := ih i.1.val (by omega) i rfl j hijlevel s
          simpa only [eq_comm] using hh
      have hU : ∀ᵐ ω ∂P,
          ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
            {t | X t ω j.1 j.2=X t ω k.1 k.2}=0 := by
        cases hN : upperNeighbor j with
        | none =>
          filter_upwards [hRef.upper_regulator_eq_zero_of_noNeighbor j hN] with ω hω
          simp [hω]
        | some v =>
          obtain ⟨i,hv,hijlevel⟩ := upperNeighbor_particle_exists j v hN
          have hi := hijlevel.trans hj
          have hij : i ≠ j := by intro h; subst i; exact (lt_irrefl _) hijlevel
          have hrest : ¬(k=i ∨ k=j) := by
            rintro (h|h)
            · subst k; omega
            · subst k; exact (lt_irrefl _) hjk
          apply hRef.upper_regulator_ae_third_contact_null hn D hI hcoef hzero hentrance
            rate hrate hr0 hrD ha hb ha0 M hM hLaw i j hij hi hj (hv ▸ hN)
            (fun t _ => gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance
              rate hrate hr0 hrD X hXm M hLaw j i hij.symm hj t) _ ⟨k,hrest⟩ T
          intro s
          have hh := ih i.1.val (by omega) i rfl j hijlevel s
          simpa only [eq_comm] using hh
      filter_upwards [hL,hU] with ω hl hu
      exact ⟨hl,hu⟩
  exact hInd j.1.val j rfl k hjk T

end MatrixBMDrift
