module
public import MatrixBMDrift.AppendixAGlobalMaximalUniqueness

/-! # Public existence-and-uniqueness consumer for the maximal local equation

This is the maximal local part of Appendix A, Proposition A.1. Infinite
lifetime and agreement with the externally conditioned diffusion law remain
separate. The certificate carries actual same-basis canonical stochastic
integrals rather than an abstract martingale representation hypothesis.
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace MatrixBMDrift




theorem DiffusionFamily.IsAdmissible.exists_unique_appendix_maximal_localSDE
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (hn : 0 < n) (rate : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (x : Row n) (hx : x ∈ positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P) :
    ∃ S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
      StronglyAdapted ℱ S.path ∧ StronglyAdapted ℱ S.noise ∧
      S.path 0 =ᵐ[P] (fun _ => x) ∧ (∀ᵐ ω ∂P, 0 < S.lifetime ω) ∧
      ∀ R : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
        ∀ᵐ ω ∂P, S.lifetime ω = R.lifetime ω ∧ ∀ t : Time, (t:ℝ≥0∞) < S.lifetime ω →
          S.path t ω = R.path t ω ∧ S.noise t ω = R.noise t ω := by
  obtain ⟨S⟩ := hD.exists_appendix_maximal_localSDE hI hentrance hn rate horder hr x hx P B hB ℱ hBa hind
  exact ⟨S,S.path_stronglyAdapted,S.noise_stronglyAdapted,S.initial_value hn,
    (S.lifetime_properties hn).mono (fun _ h => h.2.1),fun R => S.maximal_pathwise_unique R hn⟩

end MatrixBMDrift
