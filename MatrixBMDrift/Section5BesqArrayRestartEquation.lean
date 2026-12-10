module

public import MatrixBMDrift.Section5BesqArrayRestartBasis

/-! A receiving-equation certificate on a specified original filtration.
Unlike the stronger raw causal contract, this certificate is preserved by
literal deterministic restart without changing any sample path. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open MatrixBougerol.CanonicalItoTimeShift
namespace MatrixBMDrift

/-- Actual reflected array equations carried by an explicitly named Brownian
filtration. The positions, drivers and both regulators are literal supplied functions. -/
structure Section5FilteredArrayEquation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (ℱ : Filtration Time mΩ)
    (X W L U : Time → Ω → HalfArray n)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ) : Prop where
  adapted : StronglyAdapted ℱ X
  driver_adapted : StronglyAdapted ℱ W
  lower_adapted : StronglyAdapted ℱ L
  upper_adapted : StronglyAdapted ℱ U
  brownian : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P
  increment_indep : ∀ (j : Particle n) s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => W t ω j.1 j.2-W s ω j.1 j.2) inferInstance) (ℱ s) P
  geometry : ∀ᵐ ω ∂P,
    (∀ t, InHalfArray (X t ω)) ∧ Continuous (fun t => X t ω) ∧
    ∀ j : Particle n,
      IsRegulator j (lowerNeighbor j) (fun t => X t ω) (fun t => L t ω j.1 j.2) ∧
      IsRegulator j (upperNeighbor j) (fun t => X t ω) (fun t => U t ω j.1 j.2)
  sums : ∀ (j : Particle n) (t : Time),
    TendstoInMeasure P (itoSum (fun r ω => Real.sqrt (2*a (X r ω j.1 j.2)))
      (fun r ω => W r ω j.1 j.2) t) atTop (fun ω =>
        X t ω j.1 j.2-X 0 ω j.1 j.2-
          (∫ r in (0:ℝ)..(t:ℝ),b j.1 (X r.toNNReal ω j.1 j.2))-
            L t ω j.1 j.2+U t ω j.1 j.2)

/-- The supplied paper equation gives this certificate on its exact raw basis. -/
theorem IsReflectedHalfArray.filteredArrayEquation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a b) :
    Section5FilteredArrayEquation P (halfArrayDriverFiltration W (X 0) h.2.1 h.2.2.1)
      X W L U a b := by
  letI : IsProbabilityMeasure P := h.1
  refine ⟨fun t => (h.2.2.2.2.2.2.1 t).1.stronglyMeasurable,?_,
    fun t => (h.2.2.2.2.2.2.1 t).2.1.stronglyMeasurable,
    fun t => (h.2.2.2.2.2.2.1 t).2.2.stronglyMeasurable,h.2.2.2.1,?_,
    h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2⟩
  · intro t
    exact ((measurable_naturalPast W le_rfl).mono
      (show naturalPast W t ≤ naturalPast W t ⊔ MeasurableSpace.comap (X 0) inferInstance
        from le_sup_left) le_rfl).stronglyMeasurable
  · intro j s t hst
    exact halfArrayDriverFiltration_increment_indep W (X 0) h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 j hst

/-- Deterministic restart of every literal supplied equation and contact
regulator on the same probability space. No moment bound or new SDE premise
is used; uniform-sum transport comes from the genuine continuous local integral. -/
theorem Section5FilteredArrayEquation.deterministicRestart
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time mΩ} {X W L U : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : Section5FilteredArrayEquation P ℱ X W L U a b)
    (hσ : Continuous (fun z => Real.sqrt (2*a z)))
    (hb : ∀ k, ContinuousOn (b k) (Ioi 0)) (s : Time) :
    Section5FilteredArrayEquation P (shiftedFiltration ℱ s)
      (besqArrayRestartPath X s) (besqArrayRestartDriver W s)
      (besqArrayRestartPush L s) (besqArrayRestartPush U s) a b := by
  have hShiftA (Y : Time → Ω → HalfArray n) (hY : StronglyAdapted ℱ Y) :
      StronglyAdapted (shiftedFiltration ℱ s) (besqArrayRestartPush Y s) := by
    intro t
    exact (hY (s+t)).sub ((hY s).mono (ℱ.mono (by simp)))
  refine ⟨(fun t => h.adapted (s+t)),hShiftA W h.driver_adapted,
    hShiftA L h.lower_adapted,hShiftA U h.upper_adapted,
    fun j => shiftedBrownian_isBrownian (h.brownian j) s,?_,?_,?_⟩
  · intro j u v huv
    exact shiftedBrownian_increment_indep ℱ (fun t ω => W t ω j.1 j.2)
      (h.increment_indep j) s u v huv
  · filter_upwards [h.geometry] with ω hg
    refine ⟨fun t => hg.1 (s+t),hg.2.1.comp (continuous_const.add continuous_id),fun j => ?_⟩
    exact ⟨(hg.2.2 j).1.deterministicRestart s,(hg.2.2 j).2.deterministicRestart s⟩
  · intro j t
    let K := fun r ω => Real.sqrt (2*a (X r ω j.1 j.2))
    let D := fun r ω => X r ω j.1 j.2-X 0 ω j.1 j.2-
      (∫ q in (0:ℝ)..(r:ℝ),b j.1 (X q.toNNReal ω j.1 j.2))-
        L r ω j.1 j.2+U r ω j.1 j.2
    have hKa : StronglyAdapted ℱ K := fun r => hσ.comp_stronglyMeasurable
      ((continuous_apply j.2).comp_stronglyMeasurable
        ((continuous_apply j.1).comp_stronglyMeasurable (h.adapted r)))
    have hKc : ∀ᵐ ω ∂P, Continuous (fun r => K r ω) := h.geometry.mono fun ω hg =>
      hσ.comp ((continuous_apply j.2).comp ((continuous_apply j.1).comp hg.2.1))
    have hDc : ∀ᵐ ω ∂P, Continuous (fun r => D r ω) := by
      filter_upwards [h.geometry] with ω hg
      have hxc := (continuous_apply j.2).comp ((continuous_apply j.1).comp hg.2.1)
      have hbc := (hb j.1).comp_continuous hxc (fun r => (hg.1 r).1 j.1 |>.1 j.2)
      have hic : Continuous (fun r : Time => ∫ q in (0:ℝ)..(r:ℝ),b j.1 (X q.toNNReal ω j.1 j.2)) :=
        (intervalIntegral.continuous_primitive
          (fun u v => (hbc.comp continuous_real_toNNReal).intervalIntegrable u v) 0).comp
          continuous_subtype_val
      exact (((hxc.sub continuous_const).sub hic).sub (hg.2.2 j).1.2.1).add (hg.2.2 j).2.2.1
    have hKaB : StronglyAdapted ℱ (fun r ω => W r ω j.1 j.2) := fun r =>
      (continuous_apply j.2).comp_stronglyMeasurable
        ((continuous_apply j.1).comp_stronglyMeasurable (h.driver_adapted r))
    have hi := itoSum_deterministicRestart_of_limit (h.brownian j) ℱ hKaB
      (h.increment_indep j) hKa hKc hDc (h.sums j) s t
    apply TendstoInMeasure.congr_right _ hi
    filter_upwards [h.geometry] with ω hg
    have hbc := (hb j.1).comp_continuous
      ((continuous_apply j.2).comp ((continuous_apply j.1).comp hg.2.1))
      (fun r => (hg.1 r).1 j.1 |>.1 j.2)
    have hd := scalarDriftIntegral_timeShift (fun r => b j.1 (X r ω j.1 j.2)) hbc s t
    dsimp only [D,besqArrayRestartPath,besqArrayRestartPush,Pi.sub_apply]
    simp only [add_zero]
    simp_rw [intervalIntegral.integral_of_le (NNReal.zero_le_coe)]
    linarith only [hd]

end MatrixBMDrift
