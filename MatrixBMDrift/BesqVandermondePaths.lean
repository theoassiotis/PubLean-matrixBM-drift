module

public import MatrixBMDrift.BesqVandermondeKernel
public import MatrixBMDrift.ConditionedRestart
public import InterlacingDiffusions.Kernel.KilledDoobFiniteLaws
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictSupport

/-! Continuous-path support from the Vandermonde transform. The source killed
path interface and the central transition identification are explicit inputs;
all eigenintegrals and finite-horizon Doob normalization are proved. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators
open InterlacingDiffusions

namespace MatrixBMDrift

/-- The stochastic input needed from an actual collision-and-zero-killed BESQ
source. No harmonicity, transformed law, or nonarrival conclusion is a field. -/
structure BesqKilledPathSource {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (ν : ℝ) (x : Chamber n) where
  measure : Measure Ω
  probability : IsProbabilityMeasure measure
  process : Time → Ω → Row n
  measurable_process : ∀ t, Measurable (process t)
  continuous_process : ∀ᵐ ω ∂measure, Continuous (fun t => process t ω)
  lifetime : Ω → WithTop Time
  measurable_alive : ∀ t : Time, MeasurableSet {ω | (t : WithTop Time) < lifetime ω}
  before_exit : ∀ᵐ ω ∂measure, ∀ t : Time,
    (t : WithTop Time) < lifetime ω → process t ω ∈ positiveChamber n
  history : Filtration Time (inferInstance : MeasurableSpace Ω)
  adapted_live : ∀ t : Time, Measurable[history t] (liveCarrierPath x process t)
  kernel : Time → Kernel (Chamber n) (Chamber n)
  sfinite : ∀ t, IsSFiniteKernel (kernel t)
  zero : kernel 0 = Kernel.id
  add : ∀ s t, kernel (s+t) = (kernel t).comp (kernel s)
  density : ∀ t : Time, 0 < t → kernel t = besqKMPositive n ν t
  conditional_killed : ∀ s t : Time, s < t → ∀ A, MeasurableSet[history s] A →
    nnrealKilledCarrierMeasure (measure.restrict A) x process lifetime t =
      (nnrealKilledCarrierMeasure (measure.restrict A) x process lifetime s).bind (kernel (t-s))
  initial_killed : nnrealKilledCarrierMeasure measure x process lifetime 0 = Measure.dirac x

attribute [instance] BesqKilledPathSource.probability BesqKilledPathSource.sfinite

/-- Common chronological finite-dimensional laws determine the complete
process evaluation law. -/
theorem path_map_eq_of_common_markov_fdd {Ω Ξ A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : Time → Ω → A) (Y : Time → Ξ → A)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (init : Measure A) (K : MarkovTransitionFamily A)
    (hPX : HasMarkovFiniteDimensionalLaws P X init K)
    (hQY : HasMarkovFiniteDimensionalLaws Q Y init K) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  have hXm : Measurable (fun ω t => X t ω) := Measurable.of_eval hX
  have hYm : Measurable (fun ω t => Y t ω) := Measurable.of_eval hY
  have hProjY := isProjectiveLimit_map (P := Q) hYm.aemeasurable
  have hProjX := isProjectiveLimit_map (P := P) hXm.aemeasurable
  have hF : IsProjectiveLimit (P.map (fun ω t => X t ω))
      (fun I => Q.map (fun ω => I.restrict (Y · ω))) := fun I =>
    (hProjX I).trans (InterlacingDiffusions.Stochastic.map_finset_eq_of_common_markov_finite_laws
      P Q X Y hX hY init K hPX hQY I)
  exact hF.unique hProjY

/-- A continuous physical process inherits all-time chamber support from a
continuous reference with the same typed finite-dimensional laws. Fixed-time
agreement with the typed process suffices; simultaneous support is proved. -/
theorem ae_chamber_of_common_markov_fdd {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (Xobs : Time → Ω → Chamber n) (Yobs : Time → Ξ → Chamber n)
    (hX : ∀ t, Measurable (Xobs t)) (hY : ∀ t, Measurable (Yobs t))
    (init : Measure (Chamber n)) (K : MarkovTransitionFamily (Chamber n))
    (hPX : HasMarkovFiniteDimensionalLaws P Xobs init K)
    (hQY : HasMarkovFiniteDimensionalLaws Q Yobs init K)
    (T : Time) (X : Time → Ω → Row n) (hXm : ∀ t ≤ T, Measurable (X t))
    (hObs : ∀ t ≤ T, X t =ᵐ[P] fun ω => (Xobs t ω).val)
    (hXC : ∀ᵐ ω ∂P, Continuous (fun u : Iic T => X u ω))
    (hYC : ∀ᵐ ω ∂Q, Continuous (fun u : Iic T => (Yobs u ω).val)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ positiveChamber n := by
  let : Nonempty (Iic T) := ⟨⟨(0 : Time), show (0 : Time) ≤ T from bot_le⟩⟩
  have hI : Icc (0 : Time) T = Iic T := by
    ext u
    exact ⟨fun hu => hu.2, fun hu => ⟨bot_le, hu⟩⟩
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (hI ▸ isCompact_Icc)
  obtain ⟨d, hd⟩ := exists_dense_seq (Iic T)
  let res (f : Time → Chamber n) (k : ℕ) := (f (d k)).val
  have hr : Measurable res := Measurable.of_eval fun k =>
    measurable_subtype_coe.comp (measurable_pi_apply ((d k : Iic T) : Time))
  have hXp : Measurable (fun ω t => Xobs t ω) := Measurable.of_eval hX
  have hYp : Measurable (fun ω t => Yobs t ω) := Measurable.of_eval hY
  have hLaw := path_map_eq_of_common_markov_fdd P Q Xobs Yobs hX hY init K hPX hQY
  have hBelow : P.map (fun ω k => (Xobs (d k) ω).val) =
      Q.map (fun ω k => (Yobs (d k) ω).val) := by
    change P.map (res ∘ fun ω t => Xobs t ω) = Q.map (res ∘ fun ω t => Yobs t ω)
    rw [← Measure.map_map hr hXp, ← Measure.map_map hr hYp, hLaw]
  have hxM : Measurable (fun ω k => X (d k) ω) := Measurable.of_eval fun k => hXm _ (d k).property
  have hxoM : Measurable (fun ω k => (Xobs (d k) ω).val) :=
    Measurable.of_eval fun k => measurable_subtype_coe.comp (hX (d k))
  have hMod := map_eq_of_forall_ae_eq (P := P) hxM.aemeasurable hxoM.aemeasurable
    (fun k => hObs _ (d k).property)
  have hL := InterlacingDiffusions.Stochastic.ae_forall_mem_open_of_dense_evaluation_law P Q
    (fun u : Iic T => X u) (fun (u : Iic T) ω => (Yobs u ω).val)
    (fun u => hXm u u.property) (fun u => measurable_subtype_coe.comp (hY u))
    hXC hYC d hd (hMod.trans hBelow) (isOpen_orderedIn isOpen_Ioi)
    (ae_of_all _ fun ω u => (Yobs u ω).property)
  exact hL.mono fun _ hω t ht => hω ⟨t,ht⟩

namespace BesqKilledPathSource

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν : ℝ} {x : Chamber n}

/-- The only spectral input to the killed Doob construction is supplied by
the checked polynomial-moment and ordered Andréief proof. -/
theorem vandermonde_harmonic (S : BesqKilledPathSource (Ω := Ω) n ν x)
    (hν : 0 ≤ ν) (t : Time) (z : Chamber n) :
    (∫⁻ y, positiveChamberVandermonde n y ∂S.kernel t z) = positiveChamberVandermonde n z := by
  by_cases ht : t = 0
  · subst t
    rw [S.zero, Kernel.id_apply, lintegral_dirac' _ (measurable_positiveChamberVandermonde n)]
  · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
    rw [S.density t htpos]
    exact besqKMPositive_vandermonde_harmonic n hν t htpos z

/-- The genuine killed source's Vandermonde transform as a homogeneous
Markov semigroup on the positive chamber. -/
def doobSemigroup (S : BesqKilledPathSource (Ω := Ω) n ν x) (hν : 0 ≤ ν) :
    MarkovSemigroup (Chamber n) := by
  have h := hTransform_semigroup S.kernel (fun _ => (1 : ℝ≥0∞))
    (measurable_positiveChamberVandermonde n) (positiveChamberVandermonde_pos_finite n)
    (fun _ => by simp) rfl (fun _ _ => by simp) S.zero S.add
    (fun t z => by simpa using S.vandermonde_harmonic hν t z)
  exact ⟨fun t => hTransform (S.kernel t) 1 (positiveChamberVandermonde n), h.2.1, h.1, h.2.2⟩

/-- At positive time this is exactly the analytic kernel constructed above. -/
theorem doobSemigroup_kernel_pos (S : BesqKilledPathSource (Ω := Ω) n ν x) (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) :
    (S.doobSemigroup hν).kernel t = besqVandermondeKernel n ν t := by
  change hTransform (S.kernel t) 1 _ = _
  simp only [hTransform, weightedKernel, S.density t ht, besqVandermondeKernel]

/-- The literal finite-horizon change of measure of the actual killed source. -/
def horizonMeasure (S : BesqKilledPathSource (Ω := Ω) n ν x) (T : Time) : Measure Ω :=
  nnrealKilledDoobMeasure S.measure x S.process S.lifetime
    (positiveChamberVandermonde n) (fun _ => 1) T

theorem horizonMeasure_probability (S : BesqKilledPathSource (Ω := Ω) n ν x)
    (hν : 0 ≤ ν) (T : Time) : IsProbabilityMeasure (S.horizonMeasure T) := by
  exact isProbabilityMeasure_nnrealKilledDoobMeasure S.measure x S.process S.lifetime S.history
    S.measurable_alive (fun u => (S.adapted_live u).mono (S.history.le u) le_rfl) S.kernel
    (positiveChamberVandermonde n) (measurable_positiveChamberVandermonde n) (fun _ => 1)
    (fun _ => by simp) rfl (fun _ _ => by simp) (positiveChamberVandermonde_pos_finite n x)
    (fun t z => by simpa using S.vandermonde_harmonic hν t z) S.conditional_killed S.initial_killed T

/-- The full finite-dimensional laws of the stopped tilted source, derived
from its actual killed conditional transitions. -/
theorem horizonMeasure_finite_laws (S : BesqKilledPathSource (Ω := Ω) n ν x)
    (hν : 0 ≤ ν) (T : Time) :
    HasMarkovFiniteDimensionalLaws (S.horizonMeasure T)
      (fun t => liveCarrierPath x S.process (min t T : Time)) (Measure.dirac x)
      (MarkovTransitionFamily.ofStoppedSemigroup (S.doobSemigroup hν).kernel
        (S.doobSemigroup hν).isMarkov (S.doobSemigroup hν).zero (S.doobSemigroup hν).add T) := by
  exact (nnrealKilledDoobMeasure_finite_laws S.measure x S.process S.lifetime S.history
    S.measurable_alive S.adapted_live S.kernel S.zero S.add
    (positiveChamberVandermonde n) (measurable_positiveChamberVandermonde n)
    (positiveChamberVandermonde_pos_finite n) (fun _ => 1) rfl (fun _ => by simp)
    (fun _ _ => by simp) (fun t z => by simpa using S.vandermonde_harmonic hν t z)
    S.conditional_killed S.initial_killed T).2

/-- On one event, the tilted physical source stays in the chamber throughout
the horizon and its typed observations are continuous there. -/
theorem horizonMeasure_continuous_live (S : BesqKilledPathSource (Ω := Ω) n ν x)
    (T : Time) :
    ∀ᵐ ω ∂S.horizonMeasure T,
      Continuous (fun u : Iic T =>
        (liveCarrierPath x S.process (min (u : Time) T : Time) ω : Row n)) := by
  have ha := ae_survives_under_nnrealKilledDoobMeasure S.measure x S.process S.lifetime
    (positiveChamberVandermonde n) (fun _ => 1) T (S.measurable_alive T)
  have hc : ∀ᵐ ω ∂S.horizonMeasure T, Continuous (fun t => S.process t ω) :=
    (withDensity_absolutelyContinuous _ _).ae_le S.continuous_process
  have hb : ∀ᵐ ω ∂S.horizonMeasure T, ∀ t : Time,
      (t : WithTop Time) < S.lifetime ω → S.process t ω ∈ positiveChamber n :=
    (withDensity_absolutelyContinuous _ _).ae_le S.before_exit
  filter_upwards [ha, hc, hb] with ω hAlive hCont hBefore
  have he : (fun u : Iic T =>
      (liveCarrierPath x S.process (min (u : Time) T : Time) ω : Row n)) =
      fun u : Iic T => S.process u ω := by
    funext u
    have hu : min (u : Time) T = (u : Time) := min_eq_left u.property
    rw [hu]
    have hle : ((u : Time) : WithTop Time) ≤ (T : WithTop Time) :=
      WithTop.coe_le_coe.mpr u.property
    simpa only [Real.toNNReal_coe] using
      liveCarrierPath_coe_of_mem x S.process (u : Time) ω (by
        simpa only [Real.toNNReal_coe] using hBefore u (hle.trans_lt hAlive))
  rw [he]
  exact hCont.comp continuous_subtype_val

/-- Finite-horizon central paths inherit strict chamber support once their
stopped typed transition law is identified with the Vandermonde transform. -/
theorem ae_chamber_on_horizon_of_fdd {Ξ : Type*} [MeasurableSpace Ξ]
    (S : BesqKilledPathSource (Ω := Ω) n ν x) (hν : 0 ≤ ν) (T : Time)
    (P : Measure Ξ) [IsProbabilityMeasure P]
    (Xobs : Time → Ξ → Chamber n) (hXobs : ∀ t, Measurable (Xobs t))
    (hFDD : HasMarkovFiniteDimensionalLaws P Xobs (Measure.dirac x)
      (MarkovTransitionFamily.ofStoppedSemigroup (S.doobSemigroup hν).kernel
        (S.doobSemigroup hν).isMarkov (S.doobSemigroup hν).zero (S.doobSemigroup hν).add T))
    (X : Time → Ξ → Row n) (hXm : ∀ t ≤ T, Measurable (X t))
    (hRead : ∀ t ≤ T, X t =ᵐ[P] fun ω => (Xobs t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun u : Iic T => X u ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ positiveChamber n := by
  let := S.horizonMeasure_probability hν T
  exact ae_chamber_of_common_markov_fdd P (S.horizonMeasure T) Xobs
    (fun t => liveCarrierPath x S.process (min t T : Time)) hXobs
    (fun t => (S.adapted_live (min t T)).mono (S.history.le (min t T)) le_rfl)
    (Measure.dirac x) _ hFDD (S.horizonMeasure_finite_laws hν T) T X hXm hRead hCont
    (S.horizonMeasure_continuous_live T)

end BesqKilledPathSource

/-- Stopping a genuine natural-history Markov law gives the exact stopped
finite-dimensional laws used in the killed-Doob comparison. -/
theorem HasMarkovLaw.stopped_finite_laws {Ξ A : Type*} [MeasurableSpace Ξ] [MeasurableSpace A]
    {P : Measure Ξ} {X : Time → Ξ → A} {Q : MarkovSemigroup A}
    (h : HasMarkovLaw P X Q) (T : Time) :
    HasMarkovFiniteDimensionalLaws P (fun t => X (min t T)) (P.map (X 0))
      (MarkovTransitionFamily.ofStoppedSemigroup Q.kernel Q.isMarkov Q.zero Q.add T) := by
  let F : Filtration Time (inferInstance : MeasurableSpace Ξ) :=
    ⟨naturalPast X, by
      intro s t hst
      apply iSup_le
      intro u
      exact le_iSup_of_le ⟨u.val, u.property.trans hst⟩ le_rfl,
      naturalPast_le X h.2.1⟩
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event P _ _ F (fun t => X (min t T))
    (fun u => measurable_naturalPast X (min_le_left u T)) (by simp)
  intro s t hst A hA
  by_cases hsT : s ≤ T
  · have hsmin : s ≤ min t T := le_min hst hsT
    simpa only [MarkovTransitionFamily.ofStoppedSemigroup, min_eq_left hsT] using
      h.restrict_map_eq_bind hsmin A hA
  · have hsT' := le_of_not_ge hsT
    simp only [MarkovTransitionFamily.ofStoppedSemigroup, min_eq_right hsT',
      min_eq_right (hsT'.trans hst), tsub_self, Q.zero, Measure.id_comp]

/-- Deterministic interior starts: one finite-horizon comparison for each
integer horizon gives simultaneous collision and zero avoidance for all time. -/
theorem BesqKilledPathSource.ae_chamber_of_markov {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} {ν : ℝ} {x : Chamber n}
    (S : BesqKilledPathSource (Ω := Ω) n ν x) (hν : 0 ≤ ν)
    (P : Measure Ξ) (Xobs : Time → Ξ → Chamber n)
    (hLaw : HasMarkovLaw P Xobs (S.doobSemigroup hν))
    (hStart : ∀ᵐ ω ∂P, Xobs 0 ω = x)
    (X : Time → Ξ → Row n) (hXm : ∀ t, Measurable (X t))
    (hRead : ∀ t, X t =ᵐ[P] fun ω => (Xobs t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ positiveChamber n := by
  let := hLaw.1
  have hi : P.map (Xobs 0) = Measure.dirac x := by
    rw [Measure.map_congr hStart, Measure.map_const, measure_univ, one_smul]
  have hh (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (k : Time), X t ω ∈ positiveChamber n := by
    have hf := hLaw.stopped_finite_laws (k : Time)
    rw [hi] at hf
    apply S.ae_chamber_on_horizon_of_fdd hν (k : Time) P (fun t => Xobs (min t k))
      (fun t => hLaw.2.1 _) hf X (fun t _ => hXm t)
    · intro t ht
      simpa only [min_eq_left ht] using hRead t
    · exact hCont.mono fun _ hc => hc.comp continuous_subtype_val
  filter_upwards [ae_all_iff.mpr hh] with ω hω t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact hω k t hk

/-- A measurable positive-chamber version using a fixed interior fallback. -/
def chamberReadout {n : ℕ} (fallback : Chamber n) (y : Row n) : Chamber n :=
  liveCarrierPath fallback (fun (_ : Time) (z : Row n) => z) 0 y

theorem measurable_chamberReadout {n : ℕ} (fallback : Chamber n) :
    Measurable (chamberReadout fallback) :=
  liveCarrierPath_measurable (isOpen_orderedIn isOpen_Ioi).measurableSet fallback
    (fun (_ : Time) (z : Row n) => z) (fun _ => measurable_id) 0

@[simp] theorem chamberReadout_coe {n : ℕ} (fallback y : Chamber n) :
    chamberReadout fallback y.val = y := by
  apply Subtype.ext
  exact liveCarrierPath_coe_of_mem fallback (fun (_ : Time) (z : Row n) => z) 0 y.val y.property

theorem chamberReadout_coe_of_mem {n : ℕ} (fallback : Chamber n) {y : Row n}
    (hy : y ∈ positiveChamber n) : (chamberReadout fallback y).val = y :=
  liveCarrierPath_coe_of_mem fallback (fun (_ : Time) (z : Row n) => z) 0 y hy

/-- A fixed-time chamber version inherits the genuine Markov law when the
ambient transition is the inclusion of the chamber transition. -/
theorem HasMarkovLaw.map_chamberReadout {Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ}
    {P : Measure Ξ} {X : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (h : HasMarkovLaw P X Q) (fallback : Chamber n) (R : MarkovSemigroup (Chamber n))
    (hStay : ∀ t, ∀ᵐ ω ∂P, X t ω ∈ positiveChamber n)
    (hKernel : ∀ t (z : Chamber n),
      (Q.kernel t z.val).map (chamberReadout fallback) = R.kernel t z) :
    HasMarkovLaw P (fun t ω => chamberReadout fallback (X t ω)) R := by
  have hm := measurable_chamberReadout fallback
  refine ⟨h.1, fun t => hm.comp (h.2.1 t), ?_⟩
  intro s t A B hA hB
  have hsub : naturalPast (fun t ω => chamberReadout fallback (X t ω)) s ≤ naturalPast X s := by
    apply iSup_le
    intro u
    exact (MeasurableSpace.comap_le_comap_of_eq_comp _ hm rfl).trans
      (le_iSup (fun v : Iic s => MeasurableSpace.comap (X v) inferInstance) u)
  change P (A ∩ X (s+t) ⁻¹' ((chamberReadout fallback) ⁻¹' B)) = _
  rw [h.2.2 s t A ((chamberReadout fallback) ⁻¹' B) (hsub _ hA) (hm hB)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (hStay s)] with ω hω
  let z : Chamber n := ⟨X s ω, hω⟩
  have hz : chamberReadout fallback (X s ω) = z := by
    apply Subtype.ext
    exact chamberReadout_coe_of_mem fallback hω
  rw [hz]
  have he := congrArg (fun μ : Measure (Chamber n) => μ B) (hKernel t z)
  rw [Measure.map_apply hm hB] at he
  exact he

/-- Exact central spectral transition identification plus the actual killed
BESQ source implies simultaneous collision and zero avoidance, for any
continuous version started from an interior spectrum. -/
theorem BesqKilledPathSource.ae_chamber_of_central_density {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} {ν : ℝ} {x : Chamber n}
    (S : BesqKilledPathSource (Ω := Ω) n ν x) (hν : 0 ≤ ν)
    {P : Measure Ξ} {X : Time → Ξ → Row n} {Q : MarkovSemigroup (Row n)}
    (hLaw : HasMarkovLaw P X Q) (hStart : ∀ᵐ ω ∂P, X 0 ω = x.val)
    (hDensity : ∀ t : Time, 0 < t → ∀ z : Chamber n,
      HasDensityOn (Q.kernel t z.val) volume (positiveChamber n) (centralSpectralDensity ν t z.val))
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ positiveChamber n := by
  let := hLaw.1
  have hC : MeasurableSet (positiveChamber n) := (isOpen_orderedIn isOpen_Ioi).measurableSet
  have hStay (t : Time) : ∀ᵐ ω ∂P, X t ω ∈ positiveChamber n := by
    by_cases ht : t = 0
    · subst t
      exact hStart.mono fun _ hω => hω ▸ x.property
    · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
      have hs : ∀ᵐ y ∂Q.kernel t x.val, y ∈ positiveChamber n := by
        rw [(hDensity t htpos x).2.2]
        exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hC)
      have he := hLaw.map_eq_kernel hStart t
      rw [← he] at hs
      exact (ae_map_iff (hLaw.2.1 t).aemeasurable hC).mp hs
  have hKernel (t : Time) (z : Chamber n) :
      (Q.kernel t z.val).map (chamberReadout x) = (S.doobSemigroup hν).kernel t z := by
    by_cases ht : t = 0
    · subst t
      rw [Q.zero, (S.doobSemigroup hν).zero, Kernel.id_apply, Kernel.id_apply,
        Measure.map_dirac' (measurable_chamberReadout x), chamberReadout_coe]
    · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
      have he := (hDensity t htpos z).2.2.trans
        (besqVandermondeKernel_map_hasDensityOn hν t htpos z).2.2.symm
      rw [he, Measure.map_map (measurable_chamberReadout x) measurable_subtype_coe]
      have hid : chamberReadout x ∘ (Subtype.val : Chamber n → Row n) = id := by
        funext y
        exact chamberReadout_coe x y
      rw [hid, Measure.map_id, S.doobSemigroup_kernel_pos hν t htpos]
  have hTyped := hLaw.map_chamberReadout x (S.doobSemigroup hν) hStay hKernel
  apply S.ae_chamber_of_markov hν P (fun t ω => chamberReadout x (X t ω)) hTyped
    (hStart.mono fun ω hω => by rw [hω, chamberReadout_coe]) X hLaw.2.1
  · intro t
    exact (hStay t).mono fun _ ht => (chamberReadout_coe_of_mem x ht).symm
  · exact hCont

end MatrixBMDrift
