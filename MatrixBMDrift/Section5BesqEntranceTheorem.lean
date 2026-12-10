module

public import MatrixBMDrift.Section5BesqEntranceMass
public import MatrixBMDrift.BesqInteriorConditioning
import MatrixBMDrift.BesqTheorem17

/-! Lemma 5.9 at the coincident origin, with the literal transition
density and the conditioned semigroup of the actual BESQ path laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace MatrixBMDrift

/-- Convergence of the actual transition probabilities, on every
measurable test set and from arbitrary strict positive starts. -/
theorem wideBesq_zero_entrance_limit_real_apply
    {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν μ.val))
    (t : Time) (ht : 0 < t) (A : Set (Row n)) (hA : MeasurableSet A) :
    Tendsto (fun x => (Q.kernel t x).real A) (𝓝[positiveChamber n] (0 : Row n))
      (𝓝 ((wideBesqZeroEntranceMeasure ν μ t).real A)) := by
  let : IsProbabilityMeasure (wideBesqZeroEntranceMeasure ν μ t) :=
    isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ t ht
  let : IsMarkovKernel (Q.kernel t) := Q.isMarkov t
  have hStart : ∀ᶠ x in 𝓝[positiveChamber n] (0 : Row n),
      IsProbabilityMeasure (Q.kernel t x) ∧
        HasDensityOn (Q.kernel t x) volume (positiveChamber n) (driftSpectralDensity ν μ.val t x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨inferInstance, hQ x hx t ht⟩
  have hLimit := tendsto_bind_real_apply_of_density_limit volume (positiveChamber n) hStart
    (wideBesqZeroEntranceMeasure_hasDensity hν μ hμ Q hQ t ht)
    (ae_of_all _ fun y => tendsto_driftSpectralDensity_zero_from_positive hν μ hμ t y)
    (Kernel.id : Kernel (Row n) (Row n)) hA
  have hIdentity (ξ : Measure (Row n)) : ξ.bind (Kernel.id : Kernel (Row n) (Row n)) = ξ := by
    change ξ.bind Measure.dirac = ξ
    exact Measure.bind_dirac
  simpa only [hIdentity] using hLimit

/-- The BESQ origin satisfies the entrance-law assumption for the
strictly ordered nonnegative rates used in Section 4. The smallest
rate is allowed to be zero. -/
theorem lemma59_besq_zero_entrance {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    let ν := δ / 2 - 1
    ∃ Q : MarkovSemigroup (Row n),
      HasInteriorDensity Q (driftSpectralDensity ν μ.val) ∧
      IsStrictChamberEntranceLaw (wideBesqZeroEntranceMeasure ν μ) Q ∧
      ∀ (t : Time), 0 < t → ∀ A : Set (Row n), MeasurableSet A →
        Tendsto (fun x => (Q.kernel t x).real A) (𝓝[positiveChamber n] (0 : Row n))
          (𝓝 ((wideBesqZeroEntranceMeasure ν μ t).real A)) := by
  dsimp only
  have hν : 0 ≤ δ / 2 - 1 := by linarith
  obtain ⟨D, hI, _, _, hp, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  obtain ⟨Q, _, hDensity⟩ := besq_conditioning_of_admissible_closedParameters
    D δ hδ μ hμ hI hp hψ hD
  have hQ : HasInteriorDensity Q (driftSpectralDensity (δ / 2 - 1) μ.val) :=
    fun x hx => hDensity ⟨x,hx⟩
  exact ⟨Q, hQ, wideBesq_zero_entrance_of_mass hν μ hμ Q hQ
    (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ),
    wideBesq_zero_entrance_limit_real_apply hν μ hμ Q hQ⟩

/-- The positive-time zero-entrance Gibbs measures evolve according
to the supplied BESQ array dynamics, as in Proposition 5.7. -/
theorem proposition57_besq_zero
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n) (t s : Time) (ht : 0 < t)
    (hInit : P.map (X 0) = gibbsLaw hn (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
      (fun i => μ.val i / 2) (wideBesqZeroEntranceMeasure (δ/2-1) μ t))
    (hRef : IsReflectedHalfArray P X W LP UP (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i / 2))) :
    P.map (X s) = gibbsLaw hn (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
      (fun i => μ.val i / 2) (wideBesqZeroEntranceMeasure (δ/2-1) μ (t+s)) := by
  obtain ⟨Q, hQ, hEntrance, _⟩ := lemma59_besq_zero_entrance δ hδ μ hμ
  obtain ⟨hProb,hSupport,hCompatibility⟩ := hEntrance t ht
  obtain ⟨R, _, _, hR, hRun⟩ := wideBesq_supplied_top_evolved_gibbs hn δ μ hδ hμ
    (wideBesqZeroEntranceMeasure (δ/2-1) μ t) P X W LP UP hProb hSupport hInit hRef
  rw [hRun s, chamber_bind_eq_of_same_density hR hQ hSupport, hCompatibility s]

end MatrixBMDrift
