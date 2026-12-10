module

public import MatrixBMDrift.UnitaryBesselConfluenceDouble
public import MatrixBMDrift.UnitaryBesselResummation
public import MatrixBMDrift.SpectralOrbit
public import Mathlib.Topology.ExtendFrom

/-! The literal drift/central gauge is continuous through all state collisions
and has a strictly positive bound independent of the starting row. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift
open CompactHaarSchur

/-- The exact confluent Bessel gauge in the drifted spectral density. -/
def besqDriftGauge {n : ℕ} (ν : ℝ) (μ : Row n) (x : Row n) : ℝ :=
  doubleAlternant (fun a z => besselSeries ν (a*z)) μ x

private theorem monotone_mem_closure_strict {n : ℕ} (x : Row n) (hx : Monotone x) :
    x ∈ closure {z : Row n | StrictMono z} := by
  apply mem_closure_of_tendsto (tendsto_strictRowApproximation x)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact strictRowApproximation_strictMono x hx hε

/-- All collision faces, including the origin, are genuine continuous
extensions of the strict-state gauge for an arbitrary nonnegative real index. -/
theorem continuousOn_besqDriftGauge {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : Row n) (hμ : StrictMono μ) :
    ContinuousOn (besqDriftGauge ν μ) {x : Row n | Monotone x} := by
  let A := {x : Row n | StrictMono x}
  let B := {x : Row n | Monotone x}
  have hB : B ⊆ closure A := fun x hx => monotone_mem_closure_strict x hx
  have ht (x : Row n) : Tendsto (besqDriftGauge ν μ) (𝓝[A] x)
      (𝓝 (besqDriftGauge ν μ x)) :=
    tendsto_doubleAlternant_besselSeries_right_of_strict hν μ x hμ.injective
  have hc := continuousOn_extendFrom hB (fun x (_ : x ∈ B) => ⟨_,ht x⟩)
  exact hc.congr (fun x hx => (extendFrom_eq (hB hx) (ht x)).symm)

/-- The leading Schur term is exactly the product of the first Bessel
coefficients: both ordinary Vandermonde factors cancel. -/
private theorem besqDriftGauge_leading_term {n : ℕ} (ν : ℝ) (μ x : Row n)
    (hμ : StrictMono μ) (hx : StrictMono x) :
    besselSchurTerm ν μ x ⟨fun i => i.val, fun _ _ h => h⟩ =
      ∏ i : Fin n, besselCoefficient ν i.val := by
  have hquot (z : Row n) (hz : StrictMono z) :
      monomialSchurQuotient (fun i : Fin n => i.val) z = 1 := by
    unfold monomialSchurQuotient
    change (Matrix.vandermonde z).det / crossBlockVandermonde z = 1
    rw [det_vandermonde_eq_crossBlock_of_injective z hz.injective,
      div_self (crossBlockVandermonde_pos hz).ne']
  simp only [besselSchurTerm, hquot μ hμ, hquot x hx, mul_one]

/-- A strictly positive lower bound uniform over every positive strict state;
it does not deteriorate as coordinates collide or approach zero. -/
theorem besqDriftGauge_lower_strict {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ x : Row n) (hμ : StrictMono μ) (hx : StrictMono x)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hx₀ : ∀ i, 0 ≤ x i) :
    (∏ i : Fin n, besselCoefficient ν i.val) ≤ besqDriftGauge ν μ x := by
  have hs := hasSum_besselSchurTerm hν μ x hμ hx hμ₀ hx₀
  have hl := hs.summable.le_tsum ⟨fun i => i.val, fun _ _ h => h⟩
    (fun ell _ => besselSchurTerm_nonneg hν μ x hμ hx hμ₀ hx₀ ell)
  rw [hs.tsum_eq,besqDriftGauge_leading_term ν μ x hμ hx] at hl
  exact hl

/-- The same explicit lower bound holds on the full closed state chamber. -/
theorem besqDriftGauge_lower_closed {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : Row n) (hμ : StrictMono μ) (hμ₀ : ∀ i, 0 ≤ μ i)
    (x : ClosedChamber n) :
    (∏ i : Fin n, besselCoefficient ν i.val) ≤ besqDriftGauge ν μ x.val := by
  apply ge_of_tendsto (tendsto_doubleAlternant_besselSeries_right_approximation
    hν μ x.val hμ.injective x.property.2)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact besqDriftGauge_lower_strict hν μ (strictRowApproximation x.val ε) hμ
    (strictRowApproximation_strictMono x.val x.property.2 hε) hμ₀
    (fun i => (strictRowApproximation_pos x.val x.property.1 hε i).le)

/-- The literal gauge is strictly positive even at coincident or zero states. -/
theorem besqDriftGauge_pos_closed {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : Row n) (hμ : StrictMono μ) (hμ₀ : ∀ i, 0 ≤ μ i)
    (x : ClosedChamber n) : 0 < besqDriftGauge ν μ x.val := by
  apply lt_of_lt_of_le _ (besqDriftGauge_lower_closed hν μ hμ hμ₀ x)
  exact Finset.prod_pos fun i _ => besselSeries_coefficient_pos ν hν i.val

/-- On every bounded closed state chamber the exact gauge has one finite
upper bound, including all collision faces. -/
theorem exists_besqDriftGauge_upper {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : Row n) (hμ : StrictMono μ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ClosedChamber n, ‖x.val‖ ≤ R →
      besqDriftGauge ν μ x.val ≤ C := by
  let K := closedChamber n ∩ Metric.closedBall (0 : Row n) R
  have hK : IsCompact K := (isCompact_closedBall (0 : Row n) R).inter_left
    (isClosed_closedChamber n)
  have hc : ContinuousOn (besqDriftGauge ν μ) K :=
    (continuousOn_besqDriftGauge hν μ hμ).mono (fun _ hx => hx.1.2)
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  exact (hC ⟨x.val,⟨x.property,by simpa only [Metric.mem_closedBall,dist_zero_right] using hx⟩,rfl⟩).trans
    (le_max_left _ _)

end MatrixBMDrift
