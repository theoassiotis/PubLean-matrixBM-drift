module

public import InfiniteDyson.RestartGridLimit
public import InfiniteDyson.FiniteNaturalRestartAgreement

/-! Proposition 6.9 with the remaining stochastic coupling explicit. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open InterlacingDiffusions
open scoped BigOperators Classical ENNReal Topology BoundedContinuousFunction

namespace InfiniteDyson

/-- The law and parameter conclusions required from the restart coupling
on a chronological grid. Natural parameters may depend on the sample. -/
def RestartCoupledGridInput (P : ConfigurationLaw) : Prop :=
  ∀ (m : ℕ) (times : Fin (m + 2) → ℝ), StrictMono times → (∀ i, 0 < times i) →
    ∃ ξN : ℕ → Configuration, ∃ PN : ℕ → ConfigurationLaw,
    (∀ n, (ξN n).Simple ∧ FiniteDysonLaw (ξN n) (PN n)) ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := mΩ
        ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
          ∃ (XN : ℕ → Ω → Fin (m + 2) → Configuration) (X : Ω → Fin (m + 2) → Configuration),
          (∀ n, HasLaw (XN n) ((PN n).map (fun x i => x (times i))) μ) ∧
          HasLaw X (P.map (fun x i => x (times i))) μ ∧
          (∀ᵐ ω ∂μ, Tendsto (fun n => XN n ω) atTop (𝓝 (X ω)) ∧
            ∃ (b : ℝ) (v : ExtendedInitial b) (u : ℕ → ExtendedInitial b),
              NaturalData (X ω (Fin.last m).castSucc) v ∧
              (∀ n, NaturalData (XN n ω (Fin.last m).castSucc) (u n)) ∧
              ExtendedInitial.Converges u v)

/-- Exact finite-grid passage after a supplied source coupling. The
positive-time natural-domain conclusion is also kept explicit. -/
theorem TheoremAConstruction.restartProperty_of_coupledGrids
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {P : ConfigurationLaw}
    (h0 : ∀ᵐ x ∂P, x 0 = ξ)
    (hdom : ∀ s > 0, ∀ᵐ x ∂P, NaturalConfiguration (x s))
    (hc : RestartCoupledGridInput P) :
    RestartProperty Xi P ξ := by
  obtain ⟨T, hTm, hBound, hNat, hFin⟩ := hXi.exists_bounded_naturalRestartTransition
  refine ⟨h0, T, fun t ht φ => (hTm t ht φ).comp measurable_subtype_coe, hNat, hdom, ?_⟩
  intro m times tests htime hpos
  let last : Fin (m + 2) := Fin.last (m + 1)
  let prev : Fin (m + 2) := (Fin.last m).castSucc
  let dt := times last - times prev
  have hdt : 0 < dt := sub_pos.mpr (htime (by
    change ((Fin.last m).castSucc : Fin (m + 2)) < Fin.last (m + 1)
    simp))
  obtain ⟨ξN, PN, hPN, Ω, mΩ, μ, hm, XN, X, hXN, hX, hconv⟩ := hc m times htime hpos
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure μ := hm
  have hCoupling : ∀ᵐ ω ∂μ, Tendsto (fun n => XN n ω) atTop (𝓝 (X ω)) ∧
      Tendsto (fun n => T dt (tests last) (XN n ω prev)) atTop (𝓝 (T dt (tests last) (X ω prev))) := by
    filter_upwards [hconv] with ω hω
    obtain ⟨hpath, b, v, u, hv, hu, hparams⟩ := hω
    exact ⟨hpath, hXi.tendsto_restartTransition_of_naturalData hNat hv hu hparams hdt (tests last)⟩
  apply restartGrid_identity_of_coupled_limits m times tests (T dt (tests last))
    (hTm dt hdt (tests last)) (norm_nonneg _) (hBound _ _) PN P XN X hXN hX hCoupling
  intro n
  obtain ⟨l, hl, _, _, _⟩ := (hPN n).2.2.2
  obtain ⟨y, hy, he⟩ := Configuration.exists_monotoneTuple_of_hasCardinality hl
  have hs : (Configuration.ofTuple y).Simple := he.symm ▸ (hPN n).1
  let z : StrictY l := ⟨y, hy.strictMono_of_injective (injective_of_simple_ofTuple hs)⟩
  have hPz : FiniteDysonLaw (Configuration.ofTuple z.val) (PN n) := by
    change FiniteDysonLaw (Configuration.ofTuple y) (PN n)
    rw [he]
    exact (hPN n).2
  exact FiniteDysonLaw.integral_configuration_grid_restart_of_transition_agreement z hPz T hFin
    m times htime hpos tests

/-- For the family with its actual initial configuration fixed, the only
remaining restart inputs are natural-state membership and the coupled grids. -/
theorem TheoremAConstruction.restartProperty_withInitial_of_coupledGrids
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hNat : NaturalData ξ v)
    (hdom : ∀ s > 0, ∀ᵐ x ∂Xi.withInitial b v, NaturalConfiguration (x s))
    (hc : RestartCoupledGridInput (Xi.withInitial b v)) :
    RestartProperty Xi.withInitial (Xi.withInitial b v) ξ := by
  have hroot : v.rootConfiguration = ξ := Configuration.ext_mass hNat.2.2.1.1
  have h0 : ∀ᵐ x ∂Xi.withInitial b v, x 0 = ξ := by
    simpa only [hroot] using Xi.withInitial_ae_initial b v
  exact hXi.withInitial.restartProperty_of_coupledGrids h0 hdom hc

end InfiniteDyson
