module

public import InfiniteDyson.FiniteCanonicalEmbedding
public import InfiniteDyson.KernelContinuity
public import InfiniteDyson.ConfigurationAffineLaw

/-! Assembly of Assiotis–Li, Proposition 2.22 and Theorem 3.1, from the
finite Dyson kernel identification (Proposition 2.21) and the determinantal
limit input (Propositions 2.5 and 2.10). Unproved process results appear as
explicit hypotheses of the assembly theorem. -/

@[expose] public section

open Filter MeasureTheory Set

namespace InfiniteDyson

noncomputable section

/-- The finite unshifted identification, including arbitrary finite entrance
multisets, needed in Proposition 2.22. -/
def FiniteNaturalDysonKernelInput : Prop :=
  ∀ {b : ℝ} (v : ExtendedInitial b) (ξ : Configuration),
    NaturalData ξ v → IsFiniteMeasure ξ.mass →
    ∃ P : ConfigurationLaw, FiniteDysonLaw ξ P ∧ Determinantal v.times P (extendedKernel v)

/-- The determinantal construction, uniqueness and convergence used in
Theorem 3.1. Each finite time set may discard an initial segment of the
array, as needed when the approximants have different time horizons. -/
def DeterminantalKernelLimitInput : Prop :=
  ∀ (S : Set ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel),
    (∀ J : Finset ℝ, ↑J ⊆ S → ∀ᶠ N in atTop, Determinantal (↑J) (P N) (KN N)) →
    (∀ s ∈ S, ∀ t ∈ S, Continuous (fun p : ℝ × ℝ => K s p.1 t p.2)) →
    (∀ J : Finset ℝ, ↑J ⊆ S → ∀ s ∈ J, ∀ t ∈ J,
      TendstoLocallyUniformly (fun N (p : ℝ × ℝ) => KN N s p.1 t p.2)
        (fun p => K s p.1 t p.2) atTop) →
    ∃ Q : ConfigurationLaw, Determinantal S Q K ∧
      (∀ R, Determinantal S R K → SameLawOn S R Q) ∧ MarginalsConverge atTop S P Q

theorem Determinantal.mono_time {S S' : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (hS : S' ⊆ S) :
    Determinantal S' P K :=
  ⟨h.1, fun s hs t ht => h.2.1 s (hS hs) t (hS ht),
    fun J hJ n => h.2.2 J (hJ.trans hS) n⟩

theorem MarginalsConverge.congr_limit_law {S : Set ℝ} {P : ℕ → ConfigurationLaw}
    {Q R : ConfigurationLaw} (h : MarginalsConverge atTop S P Q)
    (heq : SameLawOn S Q R) : MarginalsConverge atTop S P R := by
  intro J hJ
  rw [← heq J hJ]
  exact h J hJ

private theorem exists_extendedKernel_law_from_finite_rows
    (hFinite : FiniteNaturalDysonKernelInput) (hLimit : DeterminantalKernelLimitInput)
    {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b) :
    ∃ Q : ConfigurationLaw, Determinantal v.times Q (extendedKernel v) ∧
      (∀ R, Determinantal v.times R (extendedKernel v) → SameLawOn v.times R Q) ∧
      ∃ ξ : ℕ → Configuration, ∃ P : ℕ → ConfigurationLaw,
        (∀ N, FiniteDysonLaw (ξ N) (P N)) ∧ MarginalsConverge atTop v.times P Q := by
  let u := v.finiteApproximation hb
  let ξ := v.finiteApproximationConfiguration hb
  have he (N : ℕ) : ∃ P : ConfigurationLaw,
      FiniteDysonLaw (ξ N) P ∧ Determinantal (u N).times P (extendedKernel (u N)) :=
    hFinite (u N) (ξ N) (v.finiteApproximation_naturalData hb N)
      (v.finiteApproximationConfiguration_isFiniteMeasure hb N)
  choose P hP using he
  have hK := kernelConvergesAtTimes_of_converges hb (v.finiteApproximation_converges hb)
  have hDom (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ v.times) :
      ∀ᶠ N in atTop, Determinantal (↑J) (P N) (extendedKernel (u N)) :=
    ((hK J hJ).1).mono fun N hn => (hP N).2.mono_time hn
  obtain ⟨Q, hQ, hU, hM⟩ := hLimit v.times P (fun N => extendedKernel (u N)) (extendedKernel v)
    hDom (fun _ hs _ ht => continuous_extendedKernel_fixed_times hb v hs ht)
    (fun J hJ => (hK J hJ).2)
  exact ⟨Q, hQ, hU, ξ, P, fun N => (hP N).1, hM⟩

/-- Theorem A(i) with its finite identification and determinantal limit
inputs explicit. The finite natural parameters carry their prescribed
reciprocal values. -/
theorem exists_theoremAConstruction_of_finite_and_determinantal_limits
    (hFinite : FiniteNaturalDysonKernelInput) (hLimit : DeterminantalKernelLimitInput) :
    ∃ Xi : DysonFamily, TheoremAConstruction Xi := by
  classical
  have hex {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b) :=
    exists_extendedKernel_law_from_finite_rows hFinite hLimit hb v
  let Xi : DysonFamily := fun b v =>
    if hb : 0 < b then (hex hb v).choose else 0
  have hs {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b) :
      Determinantal v.times (Xi b v) (extendedKernel v) ∧
      (∀ R, Determinantal v.times R (extendedKernel v) → SameLawOn v.times R (Xi b v)) ∧
      ∃ ξ : ℕ → Configuration, ∃ P : ℕ → ConfigurationLaw,
        (∀ N, FiniteDysonLaw (ξ N) (P N)) ∧ MarginalsConverge atTop v.times P (Xi b v) := by
    simpa only [Xi, dite_eq_left hb] using (hex hb v).choose_spec
  refine ⟨Xi, fun b hb v => ⟨(hs hb v).1, (hs hb v).2.1, (hs hb v).2.2, ?_⟩⟩
  intro u h
  have hk := kernelConvergesAtTimes_of_converges hb h
  refine ⟨hk, ?_⟩
  have hDom (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ v.times) :
      ∀ᶠ N in atTop, Determinantal (↑J) (Xi b (u N)) (extendedKernel (u N)) :=
    ((hk J hJ).1).mono fun N hn => (hs hb (u N)).1.mono_time hn
  obtain ⟨Q, hQ, _, hM⟩ := hLimit v.times (fun N => Xi b (u N)) (fun N => extendedKernel (u N))
    (extendedKernel v) hDom (fun _ hs _ ht => continuous_extendedKernel_fixed_times hb v hs ht)
    (fun J hJ => (hk J hJ).2)
  exact hM.congr_limit_law ((hs hb v).2.1 Q hQ)

/-- The affine law follows from the same explicit inputs for Theorem A(i). -/
theorem exists_theoremAConstruction_and_affine_of_finite_and_determinantal_limits
    (hFinite : FiniteNaturalDysonKernelInput) (hLimit : DeterminantalKernelLimitInput) :
    ∃ Xi : DysonFamily, TheoremAConstruction Xi ∧ TheoremAAffine Xi := by
  obtain ⟨Xi, hXi⟩ := exists_theoremAConstruction_of_finite_and_determinantal_limits hFinite hLimit
  exact ⟨Xi, hXi, theoremAAffine_of_construction Xi hXi⟩

end
end InfiniteDyson
