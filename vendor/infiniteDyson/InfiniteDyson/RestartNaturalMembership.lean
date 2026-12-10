module

public import InfiniteDyson.RestartNaturalEncoding
public import InfiniteDyson.RestartCoupledParameterConvergence

/-! Natural-state membership and common natural parameters at cutoff one,
Assiotis–Li arXiv:2609.26386v1, Proposition 6.4 and Lemma 6.17.
Density and count-concentration inputs remain explicit. -/

@[expose] public section
open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- The exact deterministic criterion for a natural parameter at a fixed cutoff. -/
theorem Configuration.exists_naturalData_iff {ξ : Configuration} {b : ℝ} :
    (∃ v : ExtendedInitial b, NaturalData ξ v) ↔
      ξ.Cutoff b ∧ squareTail ξ b < ⊤ ∧
        ∃ p : ℝ, Tendsto (reciprocalPartial ξ b) atTop (𝓝 p) := by
  constructor
  · rintro ⟨v, h⟩
    exact ⟨h.1, h.2.1, v.gamma1, h.2.2.2⟩
  · rintro ⟨hc, hs, p, hp⟩
    exact ξ.exists_naturalData_of_cutoff_squareTail_tendsto hc hs hp



theorem naturalConfiguration_iff (ξ : Configuration) :
    NaturalConfiguration ξ ↔ ∃ b : ℝ, ξ.Cutoff b ∧ squareTail ξ b < ⊤ ∧
      ∃ p : ℝ, Tendsto (reciprocalPartial ξ b) atTop (𝓝 p) := by
  simp only [NaturalConfiguration, Configuration.exists_naturalData_iff]

/-- A harmless total fallback permits pointwise selection outside the natural domain. -/
def restartEmptyParameter {b : ℝ} (hb : 0 < b) : ExtendedInitial b where
  posTail := ⟨fun _ => 0, fun _ => le_rfl, fun _ _ _ => le_rfl,
    inv_pos.mpr hb, by simp⟩
  negTail := ⟨fun _ => 0, fun _ => le_rfl, fun _ _ _ => le_rfl,
    inv_pos.mpr hb, by simp⟩
  posInner := centralInnerRoots b hb 0
  negInner := centralInnerRoots b hb 0
  zeroConvention := rfl
  gamma1 := 0
  delta := 0
  squareBound := by simp

/-- A total choice of a natural encoding wherever one exists. No measurability
of this auxiliary parameter choice is asserted or needed. -/
def restartNaturalParameter (ξ : Configuration) {b : ℝ} (hb : 0 < b) : ExtendedInitial b := by
  classical
  exact if h : ∃ v : ExtendedInitial b, NaturalData ξ v then h.choose else restartEmptyParameter hb

theorem naturalData_restartNaturalParameter {ξ : Configuration} {b : ℝ} (hb : 0 < b)
    (h : ∃ v : ExtendedInitial b, NaturalData ξ v) :
    NaturalData ξ (restartNaturalParameter ξ hb) := by
  classical
  simpa only [restartNaturalParameter, dite_eq_left h] using h.choose_spec

/-- All members of a countable coupled family have natural parameters at the
same fixed cutoff one. The parameters are constructed, rather than assumed. -/
theorem exists_ae_naturalParameters_one_of_count_events
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : ι → ConfigurationLaw) (K : ι → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j)) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : ι → Ω → ℝ → Configuration) (hZ : ∀ j, HasLaw (Z j) (P j) μ)
    (density : ι → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume)
    (hpos : ∀ j x, 0 ≤ density j x)
    {δ Lref : ℝ} (hδ : δ < 1)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ L : ℝ in atTop, ∀ j,
        μ.real {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ≤ η) :
    ∃ v : ι → Ω → ExtendedInitial 1, ∀ᵐ ω ∂μ,
      ∀ j, NaturalData (Z j ω t) (v j ω) := by
  let v : ι → Ω → ExtendedInitial 1 := fun j ω => restartNaturalParameter (Z j ω t) zero_lt_one
  refine ⟨v, ae_all_iff.mpr ?_⟩
  intro j
  have hfixed (a : ℝ) : ∀ᵐ ω ∂μ, (Z j ω t).mass {a} = 0 := by
    have hm : MeasurableSet {x : ℝ → Configuration | (x t).mass {a} = 0} :=
      measurableSet_eq_fun ((measurable_configuration_mass_apply (measurableSet_singleton a)).comp
        (measurable_pi_apply t)) measurable_const
    exact ((hZ j).ae_iff (measurableSet_setOfPred.mp hm)).mpr ((h j).ae_no_fixed_atom ht a)
  have hs : ∀ᵐ ω ∂μ, squareTail (Z j ω t) 1 < ⊤ := by
    have hm : MeasurableSet {x : ℝ → Configuration | squareTail (x t) 1 < ⊤} :=
      measurableSet_lt ((measurable_squareTail 1).comp (measurable_pi_apply t)) measurable_const
    apply ((hZ j).ae_iff (measurableSet_setOfPred.mp hm)).mpr
    exact ((h j).ae_squareTail_finite ht hα hα1 hC (hρ j)).mono (fun x hx => hx 1 zero_lt_one)
  have hp := ae_restartPrincipalValue_tendsto_of_count_events μ (fun j ω => Z j ω t)
    density hdensity hpos hδ zero_lt_one hbar hcount j
  filter_upwards [hfixed 1, hfixed (-1), hs, hp] with ω h₁ h₂ hs hp
  exact naturalData_restartNaturalParameter zero_lt_one
    ((Z j ω t).exists_naturalData_of_cutoff_squareTail_tendsto ⟨zero_lt_one,h₁,h₂⟩ hs hp)

/-- Proposition 6.4 at a fixed time, from the density estimate and supplied
count-concentration event. Cutoff one is admissible almost surely, and the
principal value used here is proved to be a genuine limit. -/
theorem Determinantal.ae_naturalData_one_of_count_events
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ x, (K t x t x).re ≤ C * (1 + |x| ^ α))
    {density : ℝ → ℝ} (hdensity : LocallyIntegrable density volume)
    (hpos : ∀ x, 0 ≤ density x) {δ Lref : ℝ} (hδ : δ < 1)
    (hbar : ∀ L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial density L) atTop (𝓝 q))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ L : ℝ in atTop,
        P.real {x | ¬RestartCountDiscrepancies (x t) density δ A L} ≤ η) :
    ∀ᵐ x ∂P, NaturalData (x t) (restartNaturalParameter (x t) zero_lt_one) := by
  letI : IsProbabilityMeasure P := h.1
  have hc : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ L : ℝ in atTop, ∀ _j : Unit,
        P.real {x | ¬RestartCountDiscrepancies (x t) density δ A L} ≤ η := by
    intro η hη
    obtain ⟨A, hA, he⟩ := hcount η hη
    exact ⟨A,hA,he.mono (fun L hL _j => hL)⟩
  have hp := ae_restartPrincipalValue_tendsto_of_count_events P
    (fun (_j : Unit) x => x t) (fun _ => density) (fun _ => hdensity) (fun _ => hpos)
    hδ zero_lt_one (fun _ => hbar) hc ()
  filter_upwards [h.ae_no_fixed_atom ht 1, h.ae_no_fixed_atom ht (-1),
    h.ae_squareTail_finite ht hα hα1 hC hρ, hp] with x h₁ h₂ hs hp
  exact naturalData_restartNaturalParameter zero_lt_one
    ((x t).exists_naturalData_of_cutoff_squareTail_tendsto
      ⟨zero_lt_one,h₁,h₂⟩ (hs 1 zero_lt_one) hp)

/-- The fixed-time natural-state conclusion of Proposition 6.4. -/
theorem Determinantal.ae_naturalConfiguration_of_count_events
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ x, (K t x t x).re ≤ C * (1 + |x| ^ α))
    {density : ℝ → ℝ} (hdensity : LocallyIntegrable density volume)
    (hpos : ∀ x, 0 ≤ density x) {δ Lref : ℝ} (hδ : δ < 1)
    (hbar : ∀ L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial density L) atTop (𝓝 q))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ L : ℝ in atTop,
        P.real {x | ¬RestartCountDiscrepancies (x t) density δ A L} ≤ η) :
    ∀ᵐ x ∂P, NaturalConfiguration (x t) :=
  (h.ae_naturalData_one_of_count_events ht hα hα1 hC hρ hdensity hpos hδ hbar hcount).mono
    (fun x hx => ⟨1, restartNaturalParameter (x t) zero_lt_one, hx⟩)

end
end InfiniteDyson
