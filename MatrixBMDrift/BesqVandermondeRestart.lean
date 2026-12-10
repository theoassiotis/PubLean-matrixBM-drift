module

public import MatrixBMDrift.BesqVandermondePaths
public import InterlacingDiffusions.Kernel.RandomInitialKilledDoob

/-! Random interior starts and positive-time restart for the BESQ Vandermonde
comparison. The random-start killed source remains an explicit stochastic input. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators
open InterlacingDiffusions

namespace MatrixBMDrift

/-- The exact killed BESQ input with an arbitrary interior initial law.
The normalizing denominator will use the actual initial row of each path. -/
structure BesqKilledRandomPathSource {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (ν : ℝ) (fallback : Chamber n) where
  measure : Measure Ω
  probability : IsProbabilityMeasure measure
  process : Time → Ω → Row n
  measurable_process : ∀ t, Measurable (process t)
  continuous_process : ∀ᵐ ω ∂measure, Continuous (fun t => process t ω)
  lifetime : Ω → WithTop Time
  measurable_alive : ∀ t : Time, MeasurableSet {ω | (t : WithTop Time) < lifetime ω}
  alive_zero : ∀ᵐ ω ∂measure, 0 < lifetime ω
  before_exit : ∀ᵐ ω ∂measure, ∀ t : Time,
    (t : WithTop Time) < lifetime ω → process t ω ∈ positiveChamber n
  history : Filtration Time (inferInstance : MeasurableSpace Ω)
  adapted_live : ∀ t : Time, Measurable[history t] (liveCarrierPath fallback process t)
  kernel : Time → Kernel (Chamber n) (Chamber n)
  sfinite : ∀ t, IsSFiniteKernel (kernel t)
  zero : kernel 0 = Kernel.id
  add : ∀ s t, kernel (s+t) = (kernel t).comp (kernel s)
  density : ∀ t : Time, 0 < t → kernel t = besqKMPositive n ν t
  conditional_killed : ∀ s t : Time, s < t → ∀ A, MeasurableSet[history s] A →
    nnrealKilledCarrierMeasure (measure.restrict A) fallback process lifetime t =
      (nnrealKilledCarrierMeasure (measure.restrict A) fallback process lifetime s).bind (kernel (t-s))

attribute [instance] BesqKilledRandomPathSource.probability BesqKilledRandomPathSource.sfinite

namespace BesqKilledRandomPathSource

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν : ℝ} {fallback : Chamber n}

theorem vandermonde_harmonic (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback)
    (hν : 0 ≤ ν) (t : Time) (z : Chamber n) :
    (∫⁻ y, positiveChamberVandermonde n y ∂S.kernel t z) = positiveChamberVandermonde n z := by
  by_cases ht : t = 0
  · subst t
    rw [S.zero, Kernel.id_apply, lintegral_dirac' _ (measurable_positiveChamberVandermonde n)]
  · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
    rw [S.density t htpos]
    exact besqKMPositive_vandermonde_harmonic n hν t htpos z

def doobSemigroup (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback) (hν : 0 ≤ ν) :
    MarkovSemigroup (Chamber n) := by
  have h := hTransform_semigroup S.kernel (fun _ => (1 : ℝ≥0∞))
    (measurable_positiveChamberVandermonde n) (positiveChamberVandermonde_pos_finite n)
    (fun _ => by simp) rfl (fun _ _ => by simp) S.zero S.add
    (fun t z => by simpa using S.vandermonde_harmonic hν t z)
  exact ⟨fun t => hTransform (S.kernel t) 1 (positiveChamberVandermonde n), h.2.1, h.1, h.2.2⟩

theorem doobSemigroup_kernel_pos (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback)
    (hν : 0 ≤ ν) (t : Time) (ht : 0 < t) :
    (S.doobSemigroup hν).kernel t = besqVandermondeKernel n ν t := by
  change hTransform (S.kernel t) 1 _ = _
  simp only [hTransform, weightedKernel, S.density t ht, besqVandermondeKernel]

/-- The literal random-start finite-horizon tilt, with its pathwise initial denominator. -/
def horizonMeasure (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback) (T : Time) : Measure Ω :=
  nnrealKilledRandomInitialDoobMeasure S.measure fallback S.process S.lifetime
    (positiveChamberVandermonde n) (fun _ => 1) T

/-- Harmonicity proves normalization and the complete stopped FDD; neither
property is assumed of the random-start source. -/
theorem horizonMeasure_finite_laws (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback)
    (hν : 0 ≤ ν) (T : Time) :
    IsProbabilityMeasure (S.horizonMeasure T) ∧
    HasMarkovFiniteDimensionalLaws (S.horizonMeasure T)
      (fun t => liveCarrierPath fallback S.process (min t T : Time))
      (S.measure.map (liveCarrierPath fallback S.process 0))
      (MarkovTransitionFamily.ofStoppedSemigroup (S.doobSemigroup hν).kernel
        (S.doobSemigroup hν).isMarkov (S.doobSemigroup hν).zero (S.doobSemigroup hν).add T) :=
  nnrealKilledRandomInitialDoobMeasure_finite_laws S.measure fallback S.process S.lifetime S.history
    S.measurable_alive S.adapted_live S.kernel S.zero S.add
    (positiveChamberVandermonde n) (measurable_positiveChamberVandermonde n)
    (positiveChamberVandermonde_pos_finite n) (fun _ => 1) rfl (fun _ => by simp)
    (fun _ _ => by simp) (fun t z => by simpa using S.vandermonde_harmonic hν t z)
    S.conditional_killed S.alive_zero T

theorem horizonMeasure_continuous_live (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback)
    (T : Time) :
    ∀ᵐ ω ∂S.horizonMeasure T,
      Continuous (fun u : Iic T =>
        (liveCarrierPath fallback S.process (min (u : Time) T : Time) ω : Row n)) := by
  have ha : ∀ᵐ ω ∂S.horizonMeasure T, (T : WithTop Time) < S.lifetime ω := by
    rw [ae_iff]
    change nnrealKilledRandomInitialDoobMeasure _ _ _ _ _ _ _ {ω | (T : WithTop Time) < S.lifetime ω}ᶜ = 0
    rw [nnrealKilledRandomInitialDoobMeasure, withDensity_apply _ (S.measurable_alive T).compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (S.measurable_alive T).compl] with ω hω
    exact indicator_of_notMem hω _
  have hc : ∀ᵐ ω ∂S.horizonMeasure T, Continuous (fun t => S.process t ω) :=
    (withDensity_absolutelyContinuous _ _).ae_le S.continuous_process
  have hb : ∀ᵐ ω ∂S.horizonMeasure T, ∀ t : Time,
      (t : WithTop Time) < S.lifetime ω → S.process t ω ∈ positiveChamber n :=
    (withDensity_absolutelyContinuous _ _).ae_le S.before_exit
  filter_upwards [ha, hc, hb] with ω hAlive hCont hBefore
  have he : (fun u : Iic T =>
      (liveCarrierPath fallback S.process (min (u : Time) T : Time) ω : Row n)) =
      fun u : Iic T => S.process u ω := by
    funext u
    have hu : min (u : Time) T = (u : Time) := min_eq_left u.property
    rw [hu]
    have hle : ((u : Time) : WithTop Time) ≤ (T : WithTop Time) := WithTop.coe_le_coe.mpr u.property
    simpa only [Real.toNNReal_coe] using
      liveCarrierPath_coe_of_mem fallback S.process (u : Time) ω (by
        simpa only [Real.toNNReal_coe] using hBefore u (hle.trans_lt hAlive))
  rw [he]
  exact hCont.comp continuous_subtype_val

/-- The comparison for arbitrary random interior initial laws. -/
theorem ae_chamber_of_markov {Ξ : Type*} [MeasurableSpace Ξ]
    (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback) (hν : 0 ≤ ν)
    (P : Measure Ξ) (Xobs : Time → Ξ → Chamber n)
    (hLaw : HasMarkovLaw P Xobs (S.doobSemigroup hν))
    (hInit : P.map (Xobs 0) = S.measure.map (liveCarrierPath fallback S.process 0))
    (X : Time → Ξ → Row n) (hXm : ∀ t, Measurable (X t))
    (hRead : ∀ t, X t =ᵐ[P] fun ω => (Xobs t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ positiveChamber n := by
  let := hLaw.1
  have hh (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (k : Time), X t ω ∈ positiveChamber n := by
    have hd := S.horizonMeasure_finite_laws hν (k : Time)
    let := hd.1
    have hf := hLaw.stopped_finite_laws (k : Time)
    rw [hInit] at hf
    apply ae_chamber_of_common_markov_fdd P (S.horizonMeasure k)
      (fun t => Xobs (min t k)) (fun t => liveCarrierPath fallback S.process (min t k : Time))
      (fun _ => hLaw.2.1 _) (fun t => (S.adapted_live (min t k)).mono (S.history.le _) le_rfl)
      _ _ hf hd.2 (k : Time) X (fun t _ => hXm t)
    · intro t ht
      simpa only [min_eq_left ht] using hRead t
    · exact hCont.mono fun _ hc => hc.comp continuous_subtype_val
    · exact S.horizonMeasure_continuous_live k
  filter_upwards [ae_all_iff.mpr hh] with ω hω t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact hω k t hk

end BesqKilledRandomPathSource

/-- Positive-time central densities preserve chamber support from any
interior initial distribution. -/
theorem HasMarkovLaw.ae_chamber_at_each_time {Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ} {ν : ℝ}
    {P : Measure Ξ} {X : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hLaw : HasMarkovLaw P X Q)
    (hInitial : ∀ᵐ ω ∂P, X 0 ω ∈ positiveChamber n)
    (hDensity : ∀ t : Time, 0 < t → ∀ z : Chamber n,
      HasDensityOn (Q.kernel t z.val) volume (positiveChamber n) (centralSpectralDensity ν t z.val)) :
    ∀ t, ∀ᵐ ω ∂P, X t ω ∈ positiveChamber n := by
  let := hLaw.1
  have hC : MeasurableSet (positiveChamber n) := (isOpen_orderedIn isOpen_Ioi).measurableSet
  intro t
  by_cases ht : t = 0
  · simpa only [ht] using hInitial
  have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
  let := Q.isMarkov t
  have h0 : ∀ᵐ z ∂P.map (X 0), z ∈ positiveChamber n :=
    (ae_map_iff (hLaw.2.1 0).aemeasurable hC).mpr hInitial
  have hs : ∀ᵐ y ∂(Q.kernel t ∘ₘ P.map (X 0)), y ∈ positiveChamber n := by
    apply Measure.ae_comp_of_ae_ae hC
    filter_upwards [h0] with z hz
    rw [(hDensity t htpos ⟨z,hz⟩).2.2]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hC)
  have he := hLaw.map_eq_bind_initial t
  rw [← he] at hs
  exact (ae_map_iff (hLaw.2.1 t).aemeasurable hC).mp hs

/-- The random interior-start comparison for a physical central Markov path.
The source initial law must equal the actual physical initial distribution. -/
theorem BesqKilledRandomPathSource.ae_chamber_of_central_density {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} {ν : ℝ} {fallback : Chamber n}
    (S : BesqKilledRandomPathSource (Ω := Ω) n ν fallback) (hν : 0 ≤ ν)
    {P : Measure Ξ} {X : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hLaw : HasMarkovLaw P X Q)
    (hInitial : ∀ᵐ ω ∂P, X 0 ω ∈ positiveChamber n)
    (hInit : P.map (fun ω => chamberReadout fallback (X 0 ω)) =
      S.measure.map (liveCarrierPath fallback S.process 0))
    (hDensity : ∀ t : Time, 0 < t → ∀ z : Chamber n,
      HasDensityOn (Q.kernel t z.val) volume (positiveChamber n) (centralSpectralDensity ν t z.val))
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ positiveChamber n := by
  have hStay := hLaw.ae_chamber_at_each_time hInitial hDensity
  have hKernel (t : Time) (z : Chamber n) :
      (Q.kernel t z.val).map (chamberReadout fallback) = (S.doobSemigroup hν).kernel t z := by
    by_cases ht : t = 0
    · subst t
      rw [Q.zero, (S.doobSemigroup hν).zero, Kernel.id_apply, Kernel.id_apply,
        Measure.map_dirac' (measurable_chamberReadout fallback), chamberReadout_coe]
    · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
      have he := (hDensity t htpos z).2.2.trans
        (besqVandermondeKernel_map_hasDensityOn hν t htpos z).2.2.symm
      rw [he, Measure.map_map (measurable_chamberReadout fallback) measurable_subtype_coe]
      have hid : chamberReadout fallback ∘ (Subtype.val : Chamber n → Row n) = id := by
        funext y
        exact chamberReadout_coe fallback y
      rw [hid, Measure.map_id, S.doobSemigroup_kernel_pos hν t htpos]
  have hTyped := hLaw.map_chamberReadout fallback (S.doobSemigroup hν) hStay hKernel
  apply S.ae_chamber_of_markov hν P (fun t ω => chamberReadout fallback (X t ω))
    hTyped hInit X hLaw.2.1
  · intro t
    exact (hStay t).mono fun _ ht => (chamberReadout_coe_of_mem fallback ht).symm
  · exact hCont

/-- Deterministic time-shifts preserve the full natural-history Markov law. -/
theorem HasMarkovLaw.shift {Ξ A : Type*} [MeasurableSpace Ξ] [MeasurableSpace A]
    {P : Measure Ξ} {X : Time → Ξ → A} {Q : MarkovSemigroup A}
    (h : HasMarkovLaw P X Q) (s : Time) :
    HasMarkovLaw P (fun t => X (s+t)) Q := by
  refine ⟨h.1, fun t => h.2.1 _, ?_⟩
  intro u t A B hA hB
  have hsub : naturalPast (fun t => X (s+t)) u ≤ naturalPast X (s+u) := by
    apply iSup_le
    intro r
    have hr : s + r.val ≤ s + u := by simpa only [add_comm] using add_le_add_left (α := Time) r.property s
    exact le_iSup_of_le ⟨s+r.val, hr⟩ le_rfl
  simpa only [add_assoc] using h.2.2 (s+u) t A B (hsub _ hA) hB

/-- A positive rational sequence decreasing to zero, used only for countable restart. -/
def chamberRestartTime (k : ℕ) : Time := ((k : Time) + 1)⁻¹

theorem chamberRestartTime_pos (k : ℕ) : 0 < chamberRestartTime k := by
  unfold chamberRestartTime
  positivity

/-- Fixed-time simplicity, genuine central transitions, and the killed BESQ
comparison after countably many positive rational times yield simultaneous
collision and zero avoidance for every positive time, from any initial row. -/
theorem ae_positive_time_chamber_of_central_density {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (fallback : Chamber n)
    (S : ℕ → BesqKilledRandomPathSource (Ω := Ω) n ν fallback)
    {P : Measure Ξ} {X : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hLaw : HasMarkovLaw P X Q)
    (hFixed : ∀ s : Time, 0 < s → ∀ᵐ ω ∂P, X s ω ∈ positiveChamber n)
    (hInit : ∀ k : ℕ,
      P.map (fun ω => chamberReadout fallback (X (chamberRestartTime k) ω)) =
        (S k).measure.map (liveCarrierPath fallback (S k).process 0))
    (hDensity : ∀ t : Time, 0 < t → ∀ z : Chamber n,
      HasDensityOn (Q.kernel t z.val) volume (positiveChamber n) (centralSpectralDensity ν t z.val))
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : Time, 0 < t → X t ω ∈ positiveChamber n := by
  have hs (k : ℕ) : ∀ᵐ ω ∂P, ∀ u : Time,
      X (chamberRestartTime k + u) ω ∈ positiveChamber n := by
    apply (S k).ae_chamber_of_central_density hν (hLaw.shift (chamberRestartTime k))
      (by simpa only [add_zero] using hFixed _ (chamberRestartTime_pos k))
      (by simpa only [add_zero] using hInit k) hDensity
    exact hCont.mono fun _ hc => hc.comp (continuous_const.add continuous_id)
  filter_upwards [ae_all_iff.mpr hs] with ω hω t ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht'
  have hkt : chamberRestartTime k ≤ t := by
    apply le_of_lt
    unfold chamberRestartTime
    exact_mod_cast (show ((k : ℝ) + 1)⁻¹ < (t : ℝ) by simpa only [one_div] using hk)
  simpa only [add_tsub_cancel_of_le hkt] using hω k (t - chamberRestartTime k)

end MatrixBMDrift
