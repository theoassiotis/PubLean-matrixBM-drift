module
public import MatrixBMDrift.AppendixAGlobalStrongLocal

/-! # Checked maximal same-basis local SDE for Appendix A

This certificate retains actual globally wellposed compact extensions and their
canonical stochastic integrals. Their adapted gluing solves (50) until a
positive maximal lifetime. Conservativity and identification with the conditioned
law are separate assertions, not fields or hypotheses of the certificate.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

structure AppendixMaximalLocalSDE (D : DiffusionFamily) {n : ℕ} (rate x : Row n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P) where
  k₀ : ℕ
  system : ∀ k, AppendixChartSystem B hB ℱ hBa hind (appendixSingularDrift D rate)
    (@appendixDiffusionCoefficient D n) (appendixCompactChart n (k₀+k)) (fun _ => x)
  initial : x ∈ appendixCompactChart n k₀
  consistent : ∀ᵐ ω ∂P, ∀ k l : ℕ, k ≤ l →
    appendixCompactExit (appendixCompactChart n (k₀+k)) (system k).Y (k+1) ω ≤
      appendixCompactExit (appendixCompactChart n (k₀+l)) (system l).Y (l+1) ω ∧
    ∀ t ≤ appendixCompactExit (appendixCompactChart n (k₀+k)) (system k).Y (k+1) ω,
      (system k).Y t ω = (system l).Y t ω

namespace AppendixMaximalLocalSDE
variable {D : DiffusionFamily} {n : ℕ} {rate x : Row n}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind)

def clock (k : ℕ) : Ω → Time :=
  appendixCompactExit (appendixCompactChart n (S.k₀+k)) (S.system k).Y (k+1)
def lifetime : Ω → ℝ≥0∞ := appendixLifetime S.clock
def path : Time → Ω → Row n := appendixAdaptedGluedPath
  (fun k => appendixCompactChart n (S.k₀+k)) (fun k => (S.system k).Y)
def noise : Time → Ω → Row n := appendixAdaptedChartProcess
  (fun k => appendixCompactChart n (S.k₀+k)) (fun k => (S.system k).Y) (fun k => (S.system k).J)

lemma path_stronglyAdapted : StronglyAdapted ℱ S.path :=
  appendixAdaptedGluedPath_stronglyAdapted ℱ _ _ (fun k => (S.system k).solution.1)
lemma noise_stronglyAdapted : StronglyAdapted ℱ S.noise :=
  appendixAdaptedChartProcess_stronglyAdapted ℱ _ _ _ (fun k => (S.system k).solution.1)
    (fun k => (S.system k).J_adapted)
lemma lifetime_aemeasurable : AEMeasurable S.lifetime P :=
  appendixLifetime_aemeasurable _ (fun k => appendixCompactExit_aemeasurable ℱ _ _
    (S.system k).solution.1 (S.system k).solution.2.1 (k+1))

lemma state_consistent : ∀ᵐ ω ∂P, ∀ k l : ℕ, k ≤ l →
    ∀ t ≤ S.clock k ω, (S.system k).Y t ω = (S.system l).Y t ω :=
  S.consistent.mono (fun _ h k l hkl => (h k l hkl).2)

lemma initial_all_charts (k : ℕ) : x ∈ appendixCompactChart n (S.k₀+k) :=
  monotone_appendixCompactChart n (Nat.le_add_right S.k₀ k) S.initial

/-- The adapted path solves the exact original equation on every prefix of
its lifetime, with noise literally equal to an actual canonical chart integral. -/
theorem local_equation : ∀ᵐ ω ∂P,
    (∀ t : Time, (t:ℝ≥0∞) < S.lifetime ω →
      ContinuousAt (fun s => S.path s ω) t ∧ ContinuousAt (fun s => S.noise s ω) t) ∧
    ∀ T : Time, (T:ℝ≥0∞) < S.lifetime ω → ∃ k, T < S.clock k ω ∧
      (∀ s ≤ T, S.path s ω = (S.system k).Y s ω ∧ S.noise s ω = (S.system k).J s ω ∧
        (S.system k).Y s ω ∈ appendixCompactChart n (S.k₀+k) ∧
        (S.system k).σ (S.path s ω) = appendixDiffusionCoefficient D (S.path s ω)) ∧
      ∀ i, S.path T ω i = x i +
        (∫ r in Ioc (0:ℝ) (T:ℝ), appendixSingularDrift D rate (S.path r.toNNReal ω) i)+S.noise T ω i := by
  exact (appendix_adapted_glued_local_equation S.system
    (fun k => isClosed_appendixCompactChart n (S.k₀+k))
    (fun k l hkl => monotone_appendixCompactChart n (Nat.add_le_add_left hkl S.k₀))
    (fun k => ae_of_all _ (fun _ => S.initial_all_charts k)) S.state_consistent).2.2

/-- Positive lifetime, strict clock growth and strict-positive chamber values. -/
theorem lifetime_properties (hn : 0 < n) : ∀ᵐ ω ∂P,
    StrictMono (fun k => S.clock k ω) ∧ 0 < S.lifetime ω ∧
      (∀ k, (S.clock k ω:ℝ≥0∞) < S.lifetime ω) ∧
      (∀ t : Time, (t:ℝ≥0∞) < S.lifetime ω → S.path t ω ∈ positiveChamber n) := by
  have hp := appendix_exhaustion_lifetime_properties hn S.k₀ S.system
    (ae_of_all _ (fun _ => S.initial)) S.consistent
  have he := appendixAdaptedGluedPath_indistinguishable _ _
    (fun k => (S.system k).solution.2.1) S.state_consistent
  filter_upwards [hp,he] with ω hω heω
  refine ⟨hω.1,hω.2.1,hω.2.2.1,?_⟩
  intro t ht
  change appendixAdaptedGluedPath _ _ t ω ∈ positiveChamber n
  rw [heω t]
  exact hω.2.2.2 t ht

/-- Finite lifetime forces exit from each compact chart before that lifetime. -/
theorem explosion_alternative (hn : 0 < n) : ∀ᵐ ω ∂P,
    ∀ T : Time, S.lifetime ω ≤ (T:ℝ≥0∞) → ∀ N : ℕ, ∃ t : Time,
      (t:ℝ≥0∞) < S.lifetime ω ∧ S.path t ω ∉ appendixCompactChart n (S.k₀+N) := by
  have hp := appendix_exhaustion_explosion_alternative hn S.k₀ S.system
    (ae_of_all _ (fun _ => S.initial)) S.consistent
  have he := appendixAdaptedGluedPath_indistinguishable _ _
    (fun k => (S.system k).solution.2.1) S.state_consistent
  filter_upwards [hp,he] with ω hω heω T hT N
  obtain ⟨t,ht,hm⟩ := hω T hT N
  exact ⟨t,ht,fun h => hm ((heω t) ▸ h)⟩

/-- Each actual clock localizes both adapted glued processes to the retained
canonical compact solution, including the terminal boundary time. -/
theorem chart_localization (hn : 0 < n) : ∀ᵐ ω ∂P, ∀ k, ∀ t ≤ S.clock k ω,
    S.path t ω = (S.system k).Y t ω ∧ S.noise t ω = (S.system k).J t ω ∧
      S.path t ω ∈ appendixCompactChart n (S.k₀+k) := by
  have hp := S.lifetime_properties hn
  have hYe := appendixAdaptedGluedPath_indistinguishable _ _
    (fun k => (S.system k).solution.2.1) S.state_consistent
  have hJcons := appendix_chart_integrals_consistent S.system
    (fun k => isClosed_appendixCompactChart n (S.k₀+k))
    (fun k l hkl => monotone_appendixCompactChart n (Nat.add_le_add_left hkl S.k₀))
    (fun k => ae_of_all _ (fun _ => S.initial_all_charts k)) S.state_consistent
  have hIe := appendixAdaptedChartProcess_indistinguishable _ _ _
    (fun k => (S.system k).solution.2.1) hJcons
  have hcont := ae_all_iff.mpr (fun k => (S.system k).solution.2.1)
  have hinit := ae_all_iff.mpr (fun k => (S.system k).solution.2.2.2.1)
  filter_upwards [hp,hYe,hIe,S.state_consistent,hJcons,hcont,hinit] with ω hp hy hi hc hj hcontinuous hzero k t ht
  have htlife : (t:ℝ≥0∞) < S.lifetime ω := (ENNReal.coe_le_coe.mpr ht).trans_lt (hp.2.2.1 k)
  have hYt : S.path t ω = (S.system k).Y t ω := (hy t).trans
    (appendixGluedPath_eq _ S.clock ω hc k t ht htlife)
  refine ⟨hYt,(hi t).trans (appendixGluedPath_eq _ S.clock ω hj k t ht htlife),?_⟩
  rw [hYt]
  have hm0 : (S.system k).Y 0 ω ∈ appendixCompactChart n (S.k₀+k) := by
    rw [hzero k]
    exact S.initial_all_charts k
  exact appendixCompactExit_prefix _ (isClosed_appendixCompactChart n (S.k₀+k))
    (S.system k).Y (k+1) ω (hcontinuous k) hm0 t ht

lemma initial_value (hn : 0 < n) : S.path 0 =ᵐ[P] (fun _ => x) := by
  filter_upwards [S.chart_localization hn,(S.system 0).solution.2.2.2.1] with ω hω hzero
  exact (hω 0 0 bot_le).1.trans hzero

end AppendixMaximalLocalSDE



theorem DiffusionFamily.IsAdmissible.exists_appendix_maximal_localSDE
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (hn : 0 < n) (rate : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (x : Row n) (hx : x ∈ positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P) :
    Nonempty (AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind) := by
  obtain ⟨k₀,S,hs,hc⟩ := hD.exists_appendix_consistent_exhaustion hI hentrance hn rate horder hr x hx
    P B hB ℱ hBa hind
  refine ⟨⟨k₀,S,?_,hc⟩⟩
  simpa only [Nat.add_zero] using hs 0

end MatrixBMDrift
