module
public import MatrixBMDrift.AppendixAGlobalChartSDE
public import MatrixBMDrift.FibrePositivity

/-! # Appendix-A coefficient regularity on the actual positive chamber -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace MatrixBMDrift

/-- Existing determinant positivity discharges the nonvanishing restriction
on the actual Section-4 chamber. -/
theorem DiffusionFamily.IsAdmissible.positiveChamber_subset_appendixRegularDomain
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (rate : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) :
    positiveChamber n ⊆ appendixRegularDomain D rate := by
  intro x hx
  refine ⟨?_, (determinantH_pos hI hD.1 (hD.2 0 le_rfl) hentrance horder hr
    (fun i => hD.2 _ (hr i)) hx).ne'⟩
  intro i
  rw [hI]
  exact hx.1 i

/-- All joint smoothness premises of the local singular SDE are established
on the paper's strict positive state chamber. -/
theorem DiffusionFamily.IsAdmissible.appendix_coefficients_smooth_positiveChamber
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (rate : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (appendixSingularDrift D rate) (positiveChamber n) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (@appendixDiffusionCoefficient D n) (positiveChamber n) := by
  have hs := hD.positiveChamber_subset_appendixRegularDomain hI hentrance rate horder hr
  have hc := hD.appendix_coefficients_contDiffOn rate hr
  exact ⟨hc.1.mono hs, hc.2.mono hs⟩

/-- Every strict positive point admits actual bounded local strong SDE charts
for equation (50), with no determinant-nonvanishing premise left to supply. -/
theorem DiffusionFamily.IsAdmissible.appendix_coefficients_localLipschitz_positiveChamber
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (rate : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (x : Row n)
    (hx : x ∈ positiveChamber n) :
    (∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K (appendixSingularDrift D rate) U) ∧
    (∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K (@appendixDiffusionCoefficient D n) U) :=
  hD.appendix_coefficients_locallyLipschitz rate hr x
    (hD.positiveChamber_subset_appendixRegularDomain hI hentrance rate horder hr hx)

end MatrixBMDrift
