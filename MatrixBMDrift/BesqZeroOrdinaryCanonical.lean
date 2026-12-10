module

public import MatrixBMDrift.BesqZeroOrdinaryBasis
public import MatrixBMDrift.BesqZeroOrdinaryLaw
public import MatrixBMDrift.BesqZeroOrdinaryMartingale
import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal

namespace MatrixBMDrift



lemma measurableSet_realPath_positive_times :
    MeasurableSet {w : RealPath | ∀ t, 0 < t → 0 < w.val t} := by
  let ε : ℕ → Time := fun n => 1 / (n+1:Time)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have h (n : ℕ) : MeasurableSet {w : RealPath | ∀ t, 0 < w.val (t+ε n)} := by
    let S : RealPath → RealPath := fun w =>
      ⟨fun t => w.val (t+ε n),w.property.comp (continuous_id.add continuous_const)⟩
    have hm : Measurable S := by
      apply Measurable.subtype_mk
      exact Measurable.of_eval fun t => (measurable_pi_apply (t+ε n)).comp measurable_subtype_coe
    exact (measurableSet_realPath_forall_mem_open isOpen_Ioi).preimage hm
  convert MeasurableSet.iInter h using 1
  ext w
  simp only [mem_iInter,mem_ofPred_eq]
  constructor
  · intro hw n t
    exact hw (t+ε n) (add_pos_of_nonneg_of_pos (show 0 ≤ t from bot_le) (hε n))
  · intro hw t ht
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt ht
    have he : ε n ≤ t := hn.le
    simpa only [tsub_add_cancel_of_le he] using hw n (t-ε n)

namespace BesqZeroOrdinarySDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {δ : ℝ} (S : BesqZeroOrdinarySDE P B hB ℱ hBa hind δ)

/-- Every actual ordinary entrance SDE with its identified Markov kernel
has the full canonical continuous-path law and compact-test generator problem. -/
theorem exists_canonical (Q : MarkovSemigroup ℝ) (hMarkov : HasMarkovLaw P S.path Q) :
    ∃ μ : Measure RealPath, IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, w.val 0 = 0 ∧ (∀ t, 0 ≤ w.val t) ∧ ∀ t, 0 < t → 0 < w.val t) ∧
      HasMarkovLaw μ (fun t w => w.val t) Q ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y) (fun _ => δ) μ := by
  obtain ⟨V,hm,heq⟩ := exists_measurable_realPath_version P S.path
    (fun t => ((S.adapted t).mono (ℱ.le t)).measurable) S.continuous 0
  refine ⟨P.map V,inferInstance,?_,?_,S.solvesDiffusionMartingaleProblem_canonical V hm heq⟩
  · have hs : ∀ᵐ w ∂P.map V, w.val 0 = 0 ∧ ∀ t, 0 < t → 0 < w.val t := by
      apply (ae_map_iff hm.aemeasurable ?_).mpr
      · filter_upwards [heq,S.initial,S.positive] with ω hh hi hp
        exact ⟨(hh 0).trans hi,fun t ht => (hh t) ▸ hp t ht⟩
      · exact (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_subtype_coe)
          measurable_const).inter measurableSet_realPath_positive_times
    filter_upwards [hs] with w hw
    refine ⟨hw.1,fun t => ?_,hw.2⟩
    by_cases ht : t = 0
    · simp [ht,hw.1]
    · exact (hw.2 t (pos_iff_ne_zero.mpr ht)).le
  · apply hasMarkovLaw_map_realPath V hm
    apply hMarkov.congr_process
    · exact fun t => ((measurable_pi_apply t).comp measurable_subtype_coe).comp hm
    · exact heq.mono fun _ hh t => (hh t).symm

end BesqZeroOrdinarySDE




theorem exists_besqZeroOrdinary_canonical {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ μ : Measure RealPath, IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, w.val 0 = 0 ∧ (∀ t, 0 ≤ w.val t) ∧ ∀ t, 0 < t → 0 < w.val t) ∧
      HasMarkovLaw μ (fun t w => w.val t) (besqMarkovSemigroup ν hν) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y) (fun _ => 2*(ν+1)) μ := by
  obtain ⟨μ,hμ,hB⟩ := exists_besqZeroOrdinary_brownianFamily
  let := hμ
  let P := InfiniteDyson.CountableBrownianBasis.productMeasure μ
  let ℱ := InfiniteDyson.CountableBrownianBasis.jointFiltration
  let B := InfiniteDyson.CountableBrownianBasis.coordinate
  let D := fun t ω => (B 1 t ω - B 0 t ω) / Real.sqrt 2
  obtain ⟨hD,hDa,hDi⟩ := hB.normalized_gap_driver_inputs (0:ℤ)
  obtain ⟨R,hRa,hR⟩ := InfiniteDyson.exists_normalized_bessel_gap hB (2*ν+1) (by linarith) (0:ℤ)
  have hR' : ∀ᵐ ω ∂P, InfiniteDyson.NonnegativeReciprocalPath ((2*ν+1)/2)
      (fun t => D t ω) (fun t => R t ω) := hR.mono fun _ h => h.1
  obtain ⟨hKa,hKc,hEq⟩ := besqZeroOrdinary_square_equation hD ℱ hDa hDi hRa hR'
  let S : BesqZeroOrdinarySDE P D hD ℱ hDa hDi (2*(ν+1)) := {
    path := fun t ω => R t ω ^ 2
    adapted := fun t => (hRa t).pow 2
    continuous := hR.mono fun _ h => h.1.1.pow 2
    initial := hR.mono fun ω h => by
      have h0 : R 0 ω = 0 := h.1.2.2.1
      simp [h0]
    nonnegative := ae_of_all _ fun _ _ => sq_nonneg _
    positive := hR.mono fun _ h t ht => sq_pos_of_pos (h.2 t ht)
    noise_adapted := hKa
    noise_continuous := hKc
    equation := hEq.mono fun ω hh T => by convert hh T using 1; ring }
  exact S.exists_canonical (besqMarkovSemigroup ν hν)
    (hasMarkovLaw_besqZeroOrdinary_radius hD ℱ hDa hDi hRa hR' hν rfl)

/-- The constructed zero entrance has the explicit density at every
positive time, together with every deterministic-time kernel marginal. -/
theorem exists_besqZeroOrdinary_canonical_with_marginals {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ μ : Measure RealPath, IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, w.val 0 = 0 ∧ (∀ t, 0 ≤ w.val t) ∧ ∀ t, 0 < t → 0 < w.val t) ∧
      HasMarkovLaw μ (fun t w => w.val t) (besqMarkovSemigroup ν hν) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y) (fun _ => 2*(ν+1)) μ ∧
      (∀ T, μ.map (fun w => w.val T) = besqTransition ν T 0) ∧
      ∀ T, 0 < T → HasDensityOn (μ.map (fun w => w.val T)) volume (Ioi 0) (besqDensity ν T 0) := by
  obtain ⟨μ,hμ,hSupport,hMarkov,hMP⟩ := exists_besqZeroOrdinary_canonical hν
  have hmap (T : Time) : μ.map (fun w => w.val T) = besqTransition ν T 0 :=
    hMarkov.map_eq_kernel (hSupport.mono fun _ hw => hw.1) T
  exact ⟨μ,hμ,hSupport,hMarkov,hMP,hmap,fun T hT => by
    rw [hmap T]
    exact hasDensityOn_besqTransition hν le_rfl T hT⟩

/-- Equivalent dimension parameterization, covering every real δ≥2. -/
theorem exists_besqZeroOrdinary_canonical_dimension {δ : ℝ} (hδ : 2 ≤ δ) :
    ∃ μ : Measure RealPath, IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, w.val 0 = 0 ∧ (∀ t, 0 ≤ w.val t) ∧ ∀ t, 0 < t → 0 < w.val t) ∧
      HasMarkovLaw μ (fun t w => w.val t)
        (besqMarkovSemigroup (δ/2-1) (by linarith)) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y) (fun _ => δ) μ := by
  have hν : 0 ≤ δ/2-1 := by linarith
  obtain ⟨μ,hμ,hSupport,hMarkov,hMP⟩ := exists_besqZeroOrdinary_canonical hν
  refine ⟨μ,hμ,hSupport,hMarkov,?_⟩
  simpa only [show 2*(δ/2-1+1) = δ by ring] using hMP

end MatrixBMDrift
