module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaVariation

/-! Original physical source gaps: measurability, sign, and time contact exclusion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

def arraySourceGap {Ω : Type*} {n : ℕ} (X : Time → Ω → HalfArray n)
    (i j : Particle n) (t : Time) (ω : Ω) : ℝ := X t ω i.1 i.2-X t ω j.1 j.2

lemma IsReflectedHalfArray.arraySourceGap_measurable
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (i j : Particle n) (t : Time) :
    StronglyMeasurable (arraySourceGap X i j t) := by
  have hm := (hRef.2.2.2.2.2.2.1 t).1.mono
    (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  exact (((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp hm)).sub
    ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp hm))).stronglyMeasurable

lemma IsReflectedHalfArray.arraySourceGap_continuous
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (i j : Particle n) :
    ∀ᵐ ω ∂P, Continuous (fun t => arraySourceGap X i j t ω) := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
  exact ((continuous_apply i.2).comp ((continuous_apply i.1).comp hp.2.1)).sub
    ((continuous_apply j.2).comp ((continuous_apply j.1).comp hp.2.1))

lemma IsReflectedHalfArray.lower_sourceGap_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (i j : Particle n)
    (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ arraySourceGap X i j t ω := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp t
  rw [arraySourceGap,sub_nonneg]
  have hh := (hp.1 t).2 i |>.1 (j.1.val,j.2.val) (by simp [hNeighbor])
  simpa only [arrayAt_particle] using hh

lemma IsReflectedHalfArray.upper_sourceGap_nonpos
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (i j : Particle n)
    (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) :
    ∀ᵐ ω ∂P, ∀ t, arraySourceGap X i j t ω ≤ 0 := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp t
  rw [arraySourceGap,sub_nonpos]
  have hh := (hp.1 t).2 i |>.2 (j.1.val,j.2.val) (by simp [hNeighbor])
  simpa only [arrayAt_particle] using hh

lemma lowerNeighbor_below_top {n : ℕ} (hn : 0 < n) (i j : Particle n)
    (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) : j.1.val < (topLevel hn).val := by
  obtain ⟨p,hp,hlt⟩ := lowerNeighbor_particle_exists i _ hNeighbor
  have hh := congrArg Prod.fst hp
  have hi := i.1.isLt
  dsimp only [topLevel] at *
  omega
lemma upperNeighbor_below_top {n : ℕ} (hn : 0 < n) (i j : Particle n)
    (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) : j.1.val < (topLevel hn).val := by
  obtain ⟨p,hp,hlt⟩ := upperNeighbor_particle_exists i _ hNeighbor
  have hh := congrArg Prod.fst hp
  have hi := i.1.isLt
  dsimp only [topLevel] at *
  omega

theorem IsReflectedHalfArray.gibbs_sourceGap_avoid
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
    (i j : Particle n) (hij : i ≠ j)
    (hBelow : i.1.val < (topLevel hn).val ∨ j.1.val < (topLevel hn).val) :
    ∀ t > 0, ∀ᵐ ω ∂P, arraySourceGap X i j t ω≠0 := by
  obtain ⟨Qtop,Q,hMarkov,hDensity,hRows,hEvolution⟩ :=
    section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U hRef M hM hLaw
  have hXm (t : Time) : Measurable (X t) :=
    (hRef.2.2.2.2.2.2.1 t).1.mono
      (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  intro t _
  rcases hBelow with hi | hj
  · exact (gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      X hXm (fun t => M.bind (Qtop.kernel t)) hEvolution i j hij hi t).mono
        (fun ω h => sub_ne_zero.mpr h)
  · exact (gibbsArray_fixedTime_scalar_ne hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      X hXm (fun t => M.bind (Qtop.kernel t)) hEvolution j i hij.symm hj t).mono
        (fun ω h => sub_ne_zero.mpr h.symm)

end MatrixBMDrift
