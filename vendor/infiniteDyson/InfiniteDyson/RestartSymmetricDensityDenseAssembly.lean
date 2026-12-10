module

public import InfiniteDyson.RestartSymmetricDensityOuter
public import InfiniteDyson.RestartSymmetricDensityCompact
public import InfiniteDyson.RestartSymmetricDensity

/-! Completion of the dense-class density bound from the compact,
interior, and outer regions, with the native expected-count input explicit. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace InfiniteDyson
noncomputable section

/-- The three source regions cover every truncation index, including those
whose finite edge lies inside the fixed compact region. Kernel convergence
then gives the same global bound for the limiting density. -/
theorem RestartClosedFamily.exists_global_density_bound_of_interior_expected_counts
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {t q A C D R : ℝ} (ht : 0 < t)
    (hq : 1 ≤ q) (hq2 : q < 2) (hA : 0 < A) (hC : 0 < C)
    (hD : 0 < D) (hR : 1 ≤ R)
    (m : ℕ → ℕ) (edge : ℕ → ℝ) (hedge : ∀ n, 0 ≤ edge n)
    (hrank : ∀ n, (m n : ℝ) ≤ A*(1+edge n+(edge n)^q))
    (hcount : ∀ n a c, a < c → (∫⁻ z, (z t).mass (Ioc a c) ∂F.law n) ≤
      ENNReal.ofReal ((C*Real.sqrt (m n))*(c-a)))
    (hinterior : ∀ n x, R ≤ |x| → 16*|x| ≤ edge n →
      restartLawDensity F.kernels t (some n) x ≤ D*(1+|x|^(q-1))) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      restartLawDensity F.kernels t j x ≤ B*(1+|x|^(q/2)) := by
  obtain ⟨B₀,hB₀,hcompact⟩ := F.exists_compact_density_bound hv ht
    (K := Icc (-R) R) isCompact_Icc
  obtain ⟨B₁,hB₁,houter⟩ := F.exists_outer_density_bound_of_expected_counts hv ht hq hA hC
    m edge hedge hrank hcount
  let B := B₀+D+B₁
  have hB : 0 < B := by dsimp [B]; linarith
  have hfinite (n : ℕ) (x : ℝ) : restartLawDensity F.kernels t (some n) x ≤
      B*(1+|x|^(q/2)) := by
    have hp : 0 ≤ |x|^(q/2) := Real.rpow_nonneg (abs_nonneg x) _
    by_cases hx : |x| ≤ R
    · have hxc : x ∈ Icc (-R) R := abs_le.mp hx
      exact (hcompact (some n) x hxc).trans (by
        have hb : B₀ ≤ B := by dsimp [B]; linarith
        nlinarith)
    · have hRx : R ≤ |x| := (lt_of_not_ge hx).le
      by_cases he : edge n ≤ 16*|x|
      · exact (houter n x he).trans (mul_le_mul_of_nonneg_right
          (show B₁ ≤ B by dsimp [B]; linarith) (by positivity))
      · have hexp : |x|^(q-1) ≤ |x|^(q/2) :=
          Real.rpow_le_rpow_of_exponent_le (hR.trans hRx) (by linarith)
        exact (hinterior n x hRx (le_of_not_ge he)).trans
          ((mul_le_mul_of_nonneg_left (show 1+|x|^(q-1) ≤ 1+|x|^(q/2) by linarith) hD.le).trans
            (mul_le_mul_of_nonneg_right (show D ≤ B by dsimp [B]; linarith) (by positivity)))
  refine ⟨B,hB,?_⟩
  intro j x
  cases j with
  | some n => exact hfinite n x
  | none =>
    have hlim := (F.tendstoLocallyUniformly_density hv ht).tendstoLocallyUniformlyOn.tendsto_at
      (mem_univ x)
    exact le_of_tendsto hlim (Eventually.of_forall fun n => hfinite n x)


/-- In symmetric dense classes the assembled global density bound discharges
all analytic density clauses of the restart control. The original-law count
concentration events remain explicit. -/
theorem RestartClosedFamily.densityCountControl_of_symmetric_dense_regions
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple) (hSym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass)
    (F : RestartClosedFamily ξ v) {t q A C D R δ : ℝ} (ht : 0 < t)
    (hq : 1 ≤ q) (hq2 : q < 2) (hA : 0 < A) (hC : 0 < C)
    (hD : 0 < D) (hR : 1 ≤ R) (hqδ : q/2 < δ) (hδ : δ < 1)
    (m : ℕ → ℕ) (edge : ℕ → ℝ) (hedge : ∀ n, 0 ≤ edge n)
    (hrank : ∀ n, (m n : ℝ) ≤ A*(1+edge n+(edge n)^q))
    (hwegner : ∀ n a c, a < c → (∫⁻ z, (z t).mass (Ioc a c) ∂F.law n) ≤
      ENNReal.ofReal ((C*Real.sqrt (m n))*(c-a)))
    (hinterior : ∀ n x, R ≤ |x| → 16*|x| ≤ edge n →
      restartLawDensity F.kernels t (some n) x ≤ D*(1+|x|^(q-1)))
    (hcount : ∀ η : ℝ, 0 < η → ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ζ ∈ E, RestartCountDiscrepancies ζ (restartLawDensity F.kernels t j) δ H L) ∧
        (((F.laws (Xi.withInitial b v)) j).map (fun x => x t)).real Eᶜ ≤ η) :
    RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t := by
  obtain ⟨B,hB,hbound⟩ := F.exists_global_density_bound_of_interior_expected_counts hv
    ht hq hq2 hA hC hD hR m edge hedge hrank hwegner hinterior
  exact F.densityCountControl_of_symmetric hXi hv hSimple hSym ht
    (by linarith : 0 ≤ q/2) hqδ hδ hB hbound hcount

end
end InfiniteDyson
