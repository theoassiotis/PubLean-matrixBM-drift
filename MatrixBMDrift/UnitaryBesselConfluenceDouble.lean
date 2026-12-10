module

public import MatrixBMDrift.UnitaryBesselConfluence

/-!
# Sequential confluence of the literal double Bessel quotient

The second spectral row is coalesced while the first row is strict. Then the
first row is coalesced against the already literal second-row jets. This gives
an exact reduction from all nonnegative closed spectra to positive strict
spectra for any separately continuous comparison function.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Filter Matrix

namespace MatrixBMDrift.CompactHaarSchur

/-- The left single alternant of the actual right-coordinate jets is the double quotient. -/
theorem doubleAlternant_eq_singleAlternant_left {n : ℕ} (f : ℝ → ℝ → ℝ)
    (u x : Row n) :
    doubleAlternant f u x =
      singleAlternant (fun j a =>
        dividedDerivative (confluenceOrder x j) (f a) (x j)) u /
          crossBlockVandermonde x := by
  unfold doubleAlternant singleAlternant
  ring

/-- When the first row is distinct, the right single alternant is the double quotient. -/
theorem doubleAlternant_eq_singleAlternant_right_of_injective {n : ℕ}
    (f : ℝ → ℝ → ℝ) (u x : Row n) (hu : Function.Injective u) :
    doubleAlternant f u x =
      singleAlternant (fun i b => f (u i) b) x / crossBlockVandermonde u := by
  unfold doubleAlternant singleAlternant
  simp only [confluenceOrder_eq_zero_of_injective hu, dividedDerivative_zero]
  have ht : (Matrix.of fun i j : Fin n =>
      dividedDerivative (confluenceOrder x j) (f (u i)) (x j)).det =
      (Matrix.of fun i j : Fin n =>
        dividedDerivative (confluenceOrder x i) (f (u j)) (x i)).det :=
    Matrix.det_transpose _
  rw [ht]
  ring

/-- Exact one-sided confluence of the first row, retaining the literal jets in the second. -/
theorem tendsto_doubleAlternant_left_of_strict {n : ℕ}
    (f : ℝ → ℝ → ℝ) (u x : Row n)
    (hg : ∀ i j, ContDiffAt ℝ (confluenceOrder u i)
      (fun a => dividedDerivative (confluenceOrder x j) (f a) (x j)) (u i)) :
    Tendsto (fun v => doubleAlternant f v x) (𝓝[{v : Row n | StrictMono v}] u)
      (𝓝 (doubleAlternant f u x)) := by
  simp_rw [doubleAlternant_eq_singleAlternant_left]
  exact (tendsto_singleAlternant_of_strict u _ hg).div_const _

/-- Exact one-sided confluence of the second row when the first row is distinct. -/
theorem tendsto_doubleAlternant_right_of_strict {n : ℕ}
    (f : ℝ → ℝ → ℝ) (u x : Row n) (hu : Function.Injective u)
    (hg : ∀ i j, ContDiffAt ℝ (confluenceOrder x i) (f (u j)) (x i)) :
    Tendsto (fun y => doubleAlternant f u y) (𝓝[{y : Row n | StrictMono y}] x)
      (𝓝 (doubleAlternant f u x)) := by
  simp_rw [doubleAlternant_eq_singleAlternant_right_of_injective f u _ hu]
  exact (tendsto_singleAlternant_of_strict x _ hg).div_const _

/-- Exact Bessel-coordinate jets, as an adapter to the public `iteratedDeriv_besselPhi` theorem. -/
theorem dividedDerivative_besselKernel {ν : ℝ} (hν : 0 ≤ ν) (a b : ℝ) (r : ℕ) :
    dividedDerivative r (fun z => besselSeries ν (a * z)) b =
      a ^ r * (besselSeries (ν + r) (a * b) /
        ((2 : ℝ) ^ r * (r.factorial : ℝ))) := by
  have he : (fun z => besselSeries ν (a * z)) = besselPhi ν (a / 2) := by
    unfold besselPhi
    funext z
    congr 1
    ring
  rw [he, dividedDerivative, iteratedDeriv_besselPhi hν (a / 2) b r]
  unfold besselPhi
  rw [show 2 * (a / 2) * b = a * b by ring, div_pow]
  ring

/-- A fixed right-coordinate divided jet of the actual Bessel kernel is smooth in its left node. -/
theorem contDiff_besselKernel_jet_left {ν : ℝ} (hν : 0 ≤ ν) (b : ℝ) (r : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a => dividedDerivative r (fun z => besselSeries ν (a * z)) b) := by
  simp_rw [dividedDerivative_besselKernel hν]
  exact (contDiff_id.pow r).mul
    (((contDiff_besselSeries (show 0 ≤ ν + r by positivity)).comp
      (contDiff_id.mul contDiff_const)).div_const _)

/-- The Bessel quotient has the exact first-row confluent limit, including collisions
already present in the second row. No additional jet regularity premise remains. -/
theorem tendsto_doubleAlternant_besselSeries_left_of_strict {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (u x : Row n) :
    Tendsto (fun v => doubleAlternant (fun a b => besselSeries ν (a * b)) v x)
      (𝓝[{v : Row n | StrictMono v}] u)
      (𝓝 (doubleAlternant (fun a b => besselSeries ν (a * b)) u x)) := by
  apply tendsto_doubleAlternant_left_of_strict
  intro i j
  exact (contDiff_besselKernel_jet_left hν (x j) (confluenceOrder x j)).contDiffAt.of_le
    (by exact_mod_cast le_top)

/-- The Bessel quotient has the exact second-row confluent limit for a distinct first row. -/
theorem tendsto_doubleAlternant_besselSeries_right_of_strict {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (u x : Row n) (hu : Function.Injective u) :
    Tendsto (fun y => doubleAlternant (fun a b => besselSeries ν (a * b)) u y)
      (𝓝[{y : Row n | StrictMono y}] x)
      (𝓝 (doubleAlternant (fun a b => besselSeries ν (a * b)) u x)) := by
  apply tendsto_doubleAlternant_right_of_strict _ u x hu
  intro i j
  exact ((contDiff_besselSeries hν).comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
    (by exact_mod_cast le_top)

/-- Explicit positive strict perturbations converge to the first-row literal Bessel confluence. -/
theorem tendsto_doubleAlternant_besselSeries_left_approximation {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (u x : Row n) (hu : Monotone u) :
    Tendsto (fun ε => doubleAlternant (fun a b => besselSeries ν (a * b))
      (strictRowApproximation u ε) x) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (doubleAlternant (fun a b => besselSeries ν (a * b)) u x)) := by
  apply (tendsto_doubleAlternant_besselSeries_left_of_strict hν u x).comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_strictRowApproximation u, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact strictRowApproximation_strictMono u hu hε

/-- Explicit positive strict perturbations converge to the second-row literal Bessel confluence. -/
theorem tendsto_doubleAlternant_besselSeries_right_approximation {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (u x : Row n) (hu : Function.Injective u) (hx : Monotone x) :
    Tendsto (fun ε => doubleAlternant (fun a b => besselSeries ν (a * b))
      u (strictRowApproximation x ε)) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (doubleAlternant (fun a b => besselSeries ν (a * b)) u x)) := by
  apply (tendsto_doubleAlternant_besselSeries_right_of_strict hν u x hu).comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_strictRowApproximation x, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact strictRowApproximation_strictMono x hx hε

/-- Equality on positive strict spectra determines the literal Bessel quotient on all
nonnegative monotone spectra, provided the comparison function is separately continuous.
The reduction uses two proved confluent limits, rather than a confluence assumption. -/
theorem doubleAlternant_besselSeries_eq_of_strict {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (F : Row n → Row n → ℝ)
    (hFl : ∀ x, Continuous (fun u => F u x))
    (hFr : ∀ u, Continuous (F u))
    (heq : ∀ u x, StrictMono u → (∀ i, 0 < u i) →
      StrictMono x → (∀ i, 0 < x i) →
      doubleAlternant (fun a b => besselSeries ν (a * b)) u x = F u x)
    (u x : Row n) (hu : Monotone u) (hx : Monotone x)
    (hu0 : ∀ i, 0 ≤ u i) (hx0 : ∀ i, 0 ≤ x i) :
    doubleAlternant (fun a b => besselSeries ν (a * b)) u x = F u x := by
  have hright (v : Row n) (hv : StrictMono v) (hv0 : ∀ i, 0 < v i) :
      doubleAlternant (fun a b => besselSeries ν (a * b)) v x = F v x := by
    have hb := tendsto_doubleAlternant_besselSeries_right_approximation hν v x hv.injective hx
    have hf := (hFr v).continuousAt.tendsto.comp (tendsto_strictRowApproximation x)
    have he : (fun ε => doubleAlternant (fun a b => besselSeries ν (a * b))
        v (strictRowApproximation x ε)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
        (fun ε => F v (strictRowApproximation x ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact heq v _ hv hv0 (strictRowApproximation_strictMono x hx hε)
        (strictRowApproximation_pos x hx0 hε)
    exact tendsto_nhds_unique (hb.congr' he) hf
  have hb := tendsto_doubleAlternant_besselSeries_left_approximation hν u x hu
  have hf := (hFl x).continuousAt.tendsto.comp (tendsto_strictRowApproximation u)
  have he : (fun ε => doubleAlternant (fun a b => besselSeries ν (a * b))
      (strictRowApproximation u ε) x) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ε => F (strictRowApproximation u ε) x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hright _ (strictRowApproximation_strictMono u hu hε)
      (strictRowApproximation_pos u hu0 hε)
  exact tendsto_nhds_unique (hb.congr' he) hf

end MatrixBMDrift.CompactHaarSchur
