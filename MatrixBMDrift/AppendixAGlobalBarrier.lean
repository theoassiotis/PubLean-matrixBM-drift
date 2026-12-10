module
public import MatrixBMDrift.AppendixAGlobalRegularity
public import MatrixBMDrift.AppendixAGlobalChamber

/-! # The reciprocal determinant gauge in the actual equation-(50) generator -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace MatrixBMDrift

def appendixReciprocalGauge {n : ℕ} (D : DiffusionFamily) (rate x : Row n) : ℝ :=
  appendixProductWeight D.eigenfunction rate x / determinantH D.eigenfunction rate x

lemma DiffusionFamily.IsAdmissible.appendix_product_contDiffAt
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate x : Row n)
    (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval) :
    ContDiffAt ℝ ((⊤:ℕ∞):WithTop ℕ∞) (appendixProductWeight D.eigenfunction rate) x := by
  apply contDiffAt_prod
  intro i _
  exact (((hD.2 _ (hr i)).eigenfunction_contDiffOn (hr i)).contDiffAt
    (D.isOpen_interval.mem_nhds (hx i))).comp x (contDiffAt_apply ℝ (fun _ : Fin n => ℝ) i x)

lemma DiffusionFamily.IsAdmissible.appendix_barrier_contDiffAt
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate x : Row n)
    (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ appendixRegularDomain D rate) :
    ContDiffAt ℝ ((⊤:ℕ∞):WithTop ℕ∞) (appendixReciprocalGauge D rate) x := by
  exact (hD.appendix_product_contDiffAt rate x hr hx.1).div
    (determinantH_contDiffAt D.eigenfunction rate x (fun i j =>
      ((hD.2 _ (hr i)).eigenfunction_contDiffOn (hr i)).contDiffAt
        (D.isOpen_interval.mem_nhds (hx.1 j)))) hx.2

lemma DiffusionFamily.IsAdmissible.appendix_barrier_pos
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (rate x : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ positiveChamber n) :
    0 < appendixReciprocalGauge D rate x := by
  apply div_pos
  · exact Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (by rw [hI]; exact hx.1 i))
  · exact determinantH_pos hI hD.1 (hD.2 0 le_rfl) hentrance horder hr (fun i => hD.2 _ (hr i)) hx

/-- The positive reciprocal gauge is locally harmonic for the literal
singular drift. This identity is used in the localized Itô/noncollision argument.
Nonexplosion requires the accompanying stochastic argument. -/
theorem DiffusionFamily.IsAdmissible.appendix_barrier_generator_zero
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate x : Row n)
    (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ appendixRegularDomain D rate) :
    (∑ i, (D.a (x i)*appendixSecondPartial (appendixReciprocalGauge D rate) i x+
      appendixSingularDrift D rate x i*appendixPartial (appendixReciprocalGauge D rate) i x)) = 0 := by
  let H := determinantH D.eigenfunction rate
  let W := appendixProductWeight D.eigenfunction rate
  have hHc : ContinuousAt H x := (determinantH_contDiffAt D.eigenfunction rate x (fun i j =>
    ((hD.2 _ (hr i)).eigenfunction_contDiffOn (hr i)).contDiffAt
      (D.isOpen_interval.mem_nhds (hx.1 j)))).continuousAt
  have hWc : ContinuousAt W x := (hD.appendix_product_contDiffAt rate x hr hx.1).continuousAt
  have hWx : W x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ((hD.2 _ (hr i)).2.2.1 _ (hx.1 i)).ne')
  have hnear : (fun y => (H y/W y)*appendixReciprocalGauge D rate y) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [hHc.eventually_ne hx.2,hWc.eventually_ne hWx] with y hHy hWy
    dsimp only [appendixReciprocalGauge,H,W]
    dsimp only [H,W] at hHy hWy
    field_simp [hHy,hWy]
  have hcoord (i : Fin n) : (fun z => (H (Function.update x i z)/W (Function.update x i z))*
      appendixReciprocalGauge D rate (Function.update x i z)) =ᶠ[𝓝 (x i)] (fun _ => 1) :=
    hnear.comp_tendsto (by simpa only [Function.update_eq_self] using
      (hasDerivAt_update x i (x i)).continuousAt.tendsto)
  have hnum : appendixWideRowGenerator D.a D.b D.eigenfunction rate
      (fun y => (H y/W y)*appendixReciprocalGauge D rate y) x = 0 := by
    unfold appendixWideRowGenerator
    apply Finset.sum_eq_zero
    intro i _
    unfold diffusionGenerator
    rw [(hcoord i).iteratedDeriv_eq 2,(hcoord i).deriv_eq]
    simp [iteratedDeriv_const]
  have hbar2 : ContDiffAt ℝ 2 (appendixReciprocalGauge D rate) x :=
    (hD.appendix_barrier_contDiffAt rate x hr hx).of_le (by norm_num)
  have hbcoord (i : Fin n) : ContDiffAt ℝ 2
      (fun z => appendixReciprocalGauge D rate (Function.update x i z)) (x i) := by
    have hb : ContDiffAt ℝ 2 (appendixReciprocalGauge D rate) (Function.update x i (x i)) := by
      simpa only [Function.update_eq_self] using hbar2
    exact hb.comp (x i) (contDiff_update (𝕜 := ℝ) 2 x i).contDiffAt
  have hformula := hD.appendixA_wide_generator_formula rate x hr hx.1 hx.2
    (appendixReciprocalGauge D rate) hbcoord
  change _ = 0
  have he := hformula.symm
  rw [hnum,zero_div] at he
  exact he

end MatrixBMDrift
