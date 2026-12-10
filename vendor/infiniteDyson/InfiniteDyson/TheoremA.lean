module

public import InfiniteDyson.Kernels

/-! Theorem A, Assiotis–Li, arXiv:2609.26386v1, §1.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal Topology

namespace InfiniteDyson

noncomputable section

abbrev DysonFamily := ∀ (b : ℝ), ExtendedInitial b → ConfigurationLaw

def KernelConvergesAtTimes {b : ℝ} (u : ℕ → ExtendedInitial b) (v : ExtendedInitial b) : Prop :=
  ∀ J : Finset ℝ, ↑J ⊆ v.times →
    (∀ᶠ N in atTop, ↑J ⊆ (u N).times) ∧
    ∀ s ∈ J, ∀ t ∈ J, TendstoLocallyUniformly
      (fun N (p : ℝ × ℝ) => extendedKernel (u N) s p.1 t p.2)
      (fun p : ℝ × ℝ => extendedKernel v s p.1 t p.2) atTop

/-- Theorem A(i), Propositions 2.21–2.22 and Theorem 3.1. -/
def TheoremAConstruction (Xi : DysonFamily) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ v : ExtendedInitial b,
    Determinantal v.times (Xi b v) (extendedKernel v) ∧
    (∀ Q, Determinantal v.times Q (extendedKernel v) → SameLawOn v.times Q (Xi b v)) ∧
    (∃ ξ : ℕ → Configuration, ∃ P : ℕ → ConfigurationLaw,
      (∀ N, FiniteDysonLaw (ξ N) (P N)) ∧ MarginalsConverge atTop v.times P (Xi b v)) ∧
    ∀ u : ℕ → ExtendedInitial b, ExtendedInitial.Converges u v →
      KernelConvergesAtTimes u v ∧ MarginalsConverge atTop v.times (fun N => Xi b (u N)) (Xi b v)

/-- Theorem A(ii), equation (1.9) and Proposition 3.10. -/
def TheoremAAffine (Xi : DysonFamily) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ v : ExtendedInitial b,
    PushLaw (Xi b (v.withScalars 0 0 (le_refl 0)))
      (fun t => t / (1 - v.gamma2 * t))
      (fun t x => (1 - v.gamma2 * t) * x - v.gamma1 * t) (Xi b v) v.times

noncomputable def squareSeparation (ξ : Configuration) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in {y : ℝ | y ≠ x ∧ y ≠ -x}, ENNReal.ofReal |y ^ 2 - x ^ 2|⁻¹ ∂ξ.mass

def UniformSquareSeparation (ξ : ℕ → Configuration) : Prop :=
  ∃ e : ℝ → ℝ,
    AntitoneOn e (Ici 0) ∧ (∀ R ≥ 0, 0 ≤ e R) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ N x, (ξ N).HasAtom x → squareSeparation (ξ N) x ≤ ENNReal.ofReal (e |x|)

/-- Theorem A(iii), (1.5) and Theorem 4.1. The inputs include infinite simple arrays. -/
def TheoremAPaths (Xi : DysonFamily) : Prop :=
  ∀ (b : ℝ) (v : ExtendedInitial b) (u : ℕ → ExtendedInitial b)
    (ξ : Configuration) (ξN : ℕ → Configuration) (r : ℕ → ℝ),
    (∀ N, (ξN N).Simple ∧ (ξN N).Cutoff b ∧ squareTail (ξN N) b < ⊤ ∧
      (u N).IsEmbedding (ξN N).mass (r N)) →
    ExtendedInitial.Converges u v → v.rootMeasure = ξ.mass → ξ.Simple → ξ.Infinite →
    UniformSquareSeparation ξN →
    v.gamma2 = 0 ∧ ∃ Q : ConfigurationPathLaw, ∃ QN : ℕ → ConfigurationPathLaw,
      ContinuousVersion (Xi b v) Q ξ ∧
      (∀ N, ContinuousVersion (Xi b (u N)) (QN N) (ξN N)) ∧
      WeakLimit atTop QN Q

def SymmetricSpaced (ξ : Configuration) : Prop :=
  ξ.Simple ∧ ξ.mass.map (fun x : ℝ => -x) = ξ.mass ∧
    ∃ d : ℝ, 0 < d ∧ ∀ x y, ξ.HasAtom x → ξ.HasAtom y → x ≠ y → d ≤ |x - y|

def PositiveRootSequence (a : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < a n) ∧ StrictMonoOn a (Ici 1) ∧ Tendsto a atTop atTop

noncomputable def symmetricRootMeasure (ε : Bool) (a : ℕ → ℝ) : Measure ℝ :=
  (if ε then Measure.dirac 0 else 0) +
  Measure.sum (fun j : ℕ => Measure.dirac (a (j + 1)) + Measure.dirac (-a (j + 1)))

def SymmetricLocalCounts (ξ : Configuration) : Prop :=
  ∃ (ε : Bool) (a : ℕ → ℝ) (q C_up c_low C_low U₀ : ℝ),
    PositiveRootSequence a ∧ ξ.mass = symmetricRootMeasure ε a ∧
    1 < q ∧ q < 2 ∧ 0 < C_up ∧ 0 < c_low ∧ 0 < C_low ∧ 0 < U₀ ∧
    (∀ u s : ℝ, 0 ≤ u → 0 < s →
      (ξ.mass (Icc (u - s) (u + s))).toReal ≤
        C_up * (1 + s * Real.rpow (1 + u) (q - 1) + Real.rpow s q)) ∧
    ∀ u s : ℝ, U₀ ≤ u → C_low * Real.rpow u (1 - q) ≤ s → s ≤ u / 4 →
      c_low * s * Real.rpow u (q - 1) ≤
        (ξ.mass (Icc (u - s) (u + s) ∩ Ioi 0)).toReal

/-- The finite-dimensional Markov identity of Definition 6.8.
The transition acts on bounded continuous tests and is measurable on the natural state space. -/
def RestartProperty (Xi : DysonFamily) (P : ConfigurationLaw) (ξ : Configuration) : Prop :=
  (∀ᵐ path ∂P, path 0 = ξ) ∧
  ∃ transition : ℝ → (Configuration →ᵇ ℝ) → Configuration → ℝ,
    (∀ t > 0, ∀ φ,
      Measurable (fun η : {η : Configuration // NaturalConfiguration η} => transition t φ η)) ∧
    (∀ t > 0, ∀ φ (η : Configuration) (b : ℝ) (v : ExtendedInitial b),
      NaturalData η v → transition t φ η = ∫ x, φ (x t) ∂Xi b v) ∧
    (∀ s > 0, ∀ᵐ x ∂P, NaturalConfiguration (x s)) ∧
    ∀ (m : ℕ) (times : Fin (m + 2) → ℝ) (tests : Fin (m + 2) → Configuration →ᵇ ℝ),
      StrictMono times → (∀ i, 0 < times i) →
      let last : Fin (m + 2) := Fin.last (m + 1)
      let prev : Fin (m + 2) := (Fin.last m).castSucc
      (∫ x, ∏ i, tests i (x (times i)) ∂P) =
        ∫ x, (∏ i : Fin (m + 1), tests i.castSucc (x (times i.castSucc))) *
          transition (times last - times prev) (tests last) (x (times prev)) ∂P

/-- Theorem A(iv), (1.6), Corollaries 6.18 and 6.24. -/
def TheoremAMarkov (Xi : DysonFamily) : Prop :=
  ∀ (ξ : Configuration) (b : ℝ) (v : ExtendedInitial b),
    NaturalData ξ v → SymmetricSpaced ξ ∨ SymmetricLocalCounts ξ →
    RestartProperty Xi (Xi b v) ξ

def PowerCounting (a : ℕ → ℝ) (q c : ℝ) : Prop :=
  PositiveRootSequence a ∧ 0 < q ∧ q < 2 ∧ 0 < c ∧
    Tendsto (fun n : ℕ => a n / Real.rpow ((n : ℝ) / c) (1 / q)) atTop (𝓝 1)

noncomputable def criticalIndex (a : ℕ → ℝ) (T : ℝ) : ℕ :=
  sSup {n : ℕ | 1 ≤ n ∧ a n ^ 2 ≤ T * (n : ℝ)}

noncomputable def sigma (a : ℕ → ℝ) (T : ℝ) : ℝ :=
  Real.sqrt (T / (criticalIndex a T : ℝ))

noncomputable def sineDensity (q : ℝ) : ℝ :=
  Real.pi⁻¹ * Real.rpow (q * Real.pi / Real.sin (Real.pi * q / 2)) (1 / (2 - q))

def Stationary (P : ConfigurationLaw) : Prop :=
  ∀ h : ℝ, SameLawOn univ (P.map (fun x t => x (t + h))) P

noncomputable def longTimeKernel {b : ℝ} (v : ExtendedInitial b) (a : ℕ → ℝ)
    (T s x t y : ℝ) : ℂ :=
  let σ := sigma a T
  (σ : ℂ) * extendedKernel v (T + σ ^ 2 * s) (σ * x) (T + σ ^ 2 * t) (σ * y)

/-- Theorem A(v), (1.7)–(1.10) and Theorem 7.1. -/
def TheoremARelaxation (Xi : DysonFamily) : Prop :=
  ∀ (ξ : Configuration) (ε : Bool) (a : ℕ → ℝ) (q c : ℝ),
    PowerCounting a q c → ξ.mass = symmetricRootMeasure ε a →
    (∃ b : ℝ, ∃ v : ExtendedInitial b, NaturalData ξ v) ∧
    ∀ (b : ℝ) (v : ExtendedInitial b), NaturalData ξ v →
      (∀ᶠ T : ℝ in atTop, IsGreatest {n : ℕ | 1 ≤ n ∧ a n ^ 2 ≤ T * (n : ℝ)}
        (criticalIndex a T)) ∧
      ∃ sine : ConfigurationLaw, ∃ scaled : ℝ → ConfigurationLaw,
        Determinantal univ sine (sineKernel (sineDensity q)) ∧ Stationary sine ∧
        (∀ᶠ T : ℝ in atTop, IsProbabilityMeasure (scaled T) ∧
          PushLaw (Xi b v) (fun t => T + sigma a T ^ 2 * t)
            (fun _ x => x / sigma a T) (scaled T) {t | 0 < T + sigma a T ^ 2 * t}) ∧
        MarginalsConverge atTop univ scaled sine ∧
        TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
          longTimeKernel v a T p.1.1 p.1.2 p.2.1 p.2.2 -
            sineKernel (sineDensity q) p.1.1 p.1.2 p.2.1 p.2.2)
          (fun _ => 0) atTop

/-- Proposition specifying the five conclusions of Theorem A at `β=2`. See `InfiniteDyson.theoremA` in `InfiniteDyson.DenseWegnerRotationProof`. -/
def TheoremA : Prop :=
  ∃ Xi : DysonFamily, TheoremAConstruction Xi ∧ TheoremAAffine Xi ∧
    TheoremAPaths Xi ∧ TheoremAMarkov Xi ∧ TheoremARelaxation Xi

end
end InfiniteDyson
