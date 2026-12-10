module

public import InfiniteDyson.RestartSymmetricDensityFinite
public import InfiniteDyson.RestartSymmetricDensityTail

/-! Actual finite and limiting symmetric diagonal densities in §6.3. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

set_option maxHeartbeats 1000000 in
/-- Symmetry of every actual closed restriction, followed by the checked
kernel limit, proves evenness of all finite and limiting densities. -/
theorem RestartClosedFamily.density_even
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple) (hSym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t) :
    ∀ j, Function.Even (restartLawDensity F.kernels t j) := by
  have hsym (n : ℕ) : (F.initial n).mass.map (fun x : ℝ => -x) = (F.initial n).mass := by
    apply ξ.symmetric_restrict hSym measurableSet_Icc
    ext x
    change (-((n + F.offset : ℕ) : ℝ) ≤ -x ∧ -x ≤ ((n + F.offset : ℕ) : ℝ)) ↔
      (-((n + F.offset : ℕ) : ℝ) ≤ x ∧ x ≤ ((n + F.offset : ℕ) : ℝ))
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hfin (n : ℕ) : IsFiniteMeasure (F.initial n).mass := by
    letI : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    refine ⟨?_⟩
    change (ξ.mass.restrict (Icc (-((n + F.offset : ℕ) : ℝ))
      ((n + F.offset : ℕ) : ℝ))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  have he (n : ℕ) (x : ℝ) : extendedKernel (F.parameter n) t (-x) t (-x) =
      extendedKernel (F.parameter n) t x t x :=
    (F.parameter n).diagonal_even_of_finite_symmetric_naturalData (F.initial n) (F.natural n)
      (hfin n) (F.simple hSimple n) (hsym n) ht x
  have htV : t ∈ v.times := hv.times_eq_positive ▸ ht
  have hloc := tendstoLocallyUniformly_extendedKernel hv.1.1 F.converges (s := t) (t := t) htV htV
  have hlim (x : ℝ) := hloc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x,x))
  intro j
  cases j with
  | some n => exact fun x => congrArg Complex.re (he n x)
  | none =>
    intro x
    have hh : Tendsto (fun n => extendedKernel (F.parameter n) t (-x) t (-x)) atTop
        (𝓝 (extendedKernel v t x t x)) :=
      (hlim x).congr' (Eventually.of_forall fun n => (he n x).symm)
    exact congrArg Complex.re (tendsto_nhds_unique (hlim (-x)) hh)

/-- The actual finite and limiting mean reciprocal-density tails vanish
identically, with precisely the integer outer-cutoff convention of §6.2. -/
theorem RestartClosedFamily.densityReciprocalPartial_eq_zero
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple) (hSym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t)
    (j : Option ℕ) (L : ℝ) (N : ℕ) :
    densityReciprocalPartial (restartLawDensity F.kernels t j) L N = 0 :=
  densityReciprocalPartial_eq_zero_of_even _ (F.density_even hv hSimple hSym ht j) L N

/-- For actual symmetric closed-truncation laws, all density regularity and
mean-tail conditions are discharged. Only the explicit sublinear bound and
original-law concentration events remain. -/
theorem RestartClosedFamily.densityCountControl_of_symmetric
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple) (hSym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t)
    {α C δ : ℝ} (hα : 0 ≤ α) (hαδ : α < δ) (hδ : δ < 1) (hC : 0 < C)
    (hbound : ∀ j x, restartLawDensity F.kernels t j x ≤ C * (1 + |x| ^ α))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ζ ∈ E, RestartCountDiscrepancies ζ (restartLawDensity F.kernels t j) δ A L) ∧
        (((F.laws (Xi.withInitial b v)) j).map (fun x => x t)).real Eᶜ ≤ η) :
    RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t := by
  obtain ⟨hreg, hpos⟩ := F.density_regular hXi hv ht
  exact RestartDensityCountControl.of_even _ _ t hα hαδ hδ hC hreg hpos
    (F.density_even hv hSimple hSym ht) hbound hcount

end
end InfiniteDyson
