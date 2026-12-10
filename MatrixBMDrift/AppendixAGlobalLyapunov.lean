module

public import MatrixBMDrift.AppendixAGlobalBarrier
public import MatrixBMDrift.AppendixAGlobalTestIto
public import MatrixBMDrift.Section3Theorem
public import MatrixBMDrift.WideDiffusionBoundaries
public import InterlacingDiffusions.Analysis.C12Cutoff
public import InterlacingDiffusions.Analysis.VectorC2Cutoff
public import InterlacingDiffusions.Stochastic.BrownianBlockIto
public import InterlacingDiffusions.Stochastic.FellerEndpoint

/-! # Physical endpoint potentials for the Appendix A generator -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open scoped BigOperators Topology NNReal ENNReal

namespace MatrixBMDrift

/-- The independent survival probability is at most one, so its reciprocal
dominates one throughout the chamber. -/
theorem DiffusionFamily.IsAdmissible.one_le_appendixReciprocalGauge
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate x : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) : 1 ≤ appendixReciprocalGauge D rate x := by
  obtain ⟨Q, hQ, _⟩ := section3 n D rate hD hAO horder hr
  obtain ⟨hH, hsurvival, _⟩ := hQ x hx
  have hW : 0 < appendixProductWeight D.eigenfunction rate x :=
    Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hx.1 i))
  have hle : ENNReal.ofReal
      (determinantH D.eigenfunction rate x / appendixProductWeight D.eigenfunction rate x) ≤ 1 := by
    let _ := independentLaw_isProbabilityMeasure hD hr hx.1
    unfold appendixProductWeight
    rw [← hsurvival]
    calc
      _ ≤ (independentLaw (fun i => D.paths (rate i)) x) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hratio : determinantH D.eigenfunction rate x / appendixProductWeight D.eigenfunction rate x ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using hle)
  exact (one_le_div hH).mpr ((div_le_iff₀ hW).mp hratio |>.trans_eq (one_mul _))

/-- The scalar Feller potential has generator one under its own wide law. -/
def appendixScalarPotential (D : DiffusionFamily) (rate z : ℝ) : ℝ :=
  scalarFellerPotential D.a (wideDrift D.a D.b (D.eigenfunction rate)) 1 1 1 z

/-- A nonnegative sum of scalar physical endpoint potentials. -/
def appendixEndpointPotential {n : ℕ} (D : DiffusionFamily) (rate x : Row n) : ℝ :=
  1 + ∑ i, appendixScalarPotential D (rate i) (x i)

/-- Dividing the scalar endpoint potential by the survival gauge adds control
of collisions while retaining the exact wide generator calculation. -/
def appendixLyapunov {n : ℕ} (D : DiffusionFamily) (rate x : Row n) : ℝ :=
  appendixReciprocalGauge D rate x * appendixEndpointPotential D rate x

private theorem DiffusionFamily.IsAdmissible.appendixScalarPotential_contDiffAt
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    {rate z : ℝ} (hr : 0 ≤ rate) (hz : z ∈ Ioi (0 : ℝ)) :
    ContDiffAt ℝ 2 (appendixScalarPotential D rate) z := by
  have R := hD.1.wideDrift_regularOn (hD.2 _ hr) hr hI
  exact (R.fellerPotential_contDiffOn (by simp) zero_lt_one (by simp)).contDiffAt
    (isOpen_Ioi.mem_nhds hz)

/-- The combined potential is twice continuously differentiable on the
regular domain, so it is available as a localized Dynkin test. -/
theorem DiffusionFamily.IsAdmissible.appendixLyapunov_contDiffAt
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    {n : ℕ} (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ appendixRegularDomain D rate) :
    ContDiffAt ℝ 2 (appendixLyapunov D rate) x := by
  have hp : ContDiffAt ℝ 2 (appendixEndpointPotential D rate) x := by
    unfold appendixEndpointPotential
    apply contDiffAt_const.add
    apply ContDiffAt.sum
    intro i _
    exact (hD.appendixScalarPotential_contDiffAt hI (hr i) (hI ▸ hx.1 i)).comp x
      (contDiffAt_apply ℝ (fun _ : Fin n => ℝ) i x)
  exact ((hD.appendix_barrier_contDiffAt rate x hr hx).of_le (by norm_num)).mul hp

/-- Each coordinate's Feller potential diverges along both tails of an
interior exhaustion under the same physical boundary assumptions. -/
theorem DiffusionFamily.IsAdmissible.appendixScalarPotential_tendsto
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {rate : ℝ} (hr : 0 ≤ rate)
    (hYW : YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction rate)))
    (E : ScalarInteriorExhaustion (Ioi 0) 1) :
    Tendsto (appendixScalarPotential D rate ∘ E.lower) atTop atTop ∧
      Tendsto (appendixScalarPotential D rate ∘ E.upper) atTop atTop := by
  have R := hD.1.wideDrift_regularOn (hD.2 _ hr) hr hI
  have hb := hD.1.wideDrift_interlacing_boundary_bounds (hD.2 _ hr) hr hI hentrance hYW
  exact ⟨E.fellerPotential_lower_tendsto_of_lowerSigma_eq_top R (by simp) zero_lt_one (by simp) hb.1,
    E.fellerPotential_upper_tendsto_of_upperSigma_eq_top R (by simp) zero_lt_one (by simp) hb.2.1⟩

private theorem appendixEndpointPotential_update {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (i : Fin n) (z : ℝ) :
    appendixEndpointPotential D rate (Function.update x i z) =
      (1 + ∑ j ∈ Finset.univ.erase i, appendixScalarPotential D (rate j) (x j)) +
        appendixScalarPotential D (rate i) z := by
  classical
  unfold appendixEndpointPotential
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← add_assoc, Function.update_self]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- For the singular equation the generator of the combined potential is
exactly the width times the reciprocal survival gauge. -/
theorem DiffusionFamily.IsAdmissible.appendixLyapunov_generator
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    {n : ℕ} (rate x : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ appendixRegularDomain D rate) :
    (∑ i, (D.a (x i)*appendixSecondPartial (appendixLyapunov D rate) i x +
      appendixSingularDrift D rate x i*appendixPartial (appendixLyapunov D rate) i x)) =
      n * appendixReciprocalGauge D rate x := by
  let H := determinantH D.eigenfunction rate
  let W := appendixProductWeight D.eigenfunction rate
  have hpos (i : Fin n) : x i ∈ Ioi (0 : ℝ) := hI ▸ hx.1 i
  have hψpos (i : Fin n) : 0 < D.eigenfunction (rate i) (x i) :=
    (hD.2 _ (hr i)).2.2.1 _ (hx.1 i)
  have hWx : W x ≠ 0 := (Finset.prod_pos (fun i _ => hψpos i)).ne'
  have hHc : ContinuousAt H x := (determinantH_contDiffAt D.eigenfunction rate x (fun i j =>
    ((hD.2 _ (hr i)).eigenfunction_contDiffOn (hr i)).contDiffAt
      (D.isOpen_interval.mem_nhds (hx.1 j)))).continuousAt
  have hWc : ContinuousAt W x := (hD.appendix_product_contDiffAt rate x hr hx.1).continuousAt
  have hnear : (fun y => (H y/W y)*appendixLyapunov D rate y) =ᶠ[𝓝 x]
      appendixEndpointPotential D rate := by
    filter_upwards [hHc.eventually_ne hx.2,hWc.eventually_ne hWx] with y hHy hWy
    change (H y/W y)*((W y/H y)*appendixEndpointPotential D rate y) = _
    field_simp
  have hf (i : Fin n) : ContDiffAt ℝ 2
      (fun z => appendixLyapunov D rate (Function.update x i z)) (x i) := by
    have hg : ContDiffAt ℝ 2 (appendixLyapunov D rate) (Function.update x i (x i)) := by
      simpa only [Function.update_eq_self] using hD.appendixLyapunov_contDiffAt hI rate x hr hx
    exact hg.comp (x i) (contDiff_update (𝕜 := ℝ) 2 x i).contDiffAt
  have hgen : appendixWideRowGenerator D.a D.b D.eigenfunction rate
      (fun y => (H y/W y)*appendixLyapunov D rate y) x = n := by
    unfold appendixWideRowGenerator
    trans ∑ _i : Fin n, (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro i _
      have hi : (fun z => H (Function.update x i z) / W (Function.update x i z) *
          appendixLyapunov D rate (Function.update x i z)) =ᶠ[𝓝 (x i)]
          (fun z => appendixEndpointPotential D rate (Function.update x i z)) :=
        hnear.comp_tendsto (show Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) by
        simpa only [Function.update_eq_self] using
          (hasDerivAt_update x i (x i)).continuousAt.tendsto)
      unfold diffusionGenerator
      rw [hi.iteratedDeriv_eq 2, hi.deriv_eq]
      simp_rw [appendixEndpointPotential_update]
      rw [iteratedDeriv_const_add (by decide : 0 < 2), deriv_const_add]
      have R := hD.1.wideDrift_regularOn (hD.2 _ (hr i)) (hr i) hI
      rw [← diffusionGenerator, diffusionGenerator_eq_scalarDiffusionGenerator]
      exact R.fellerPotential_generator (by simp) zero_lt_one (by simp) (hpos i)
    · simp
  have he := (hD.appendixA_wide_generator_formula rate x hr hx.1 hx.2
    (appendixLyapunov D rate) hf).symm
  change _ = appendixWideRowGenerator D.a D.b D.eigenfunction rate
    (fun y => (H y/W y)*appendixLyapunov D rate y) x / (H x/W x) at he
  unfold appendixSingularDrift
  rw [he, hgen]
  simp only [appendixReciprocalGauge, H, W, div_eq_mul_inv, mul_inv_rev, inv_inv]

/-- The combined potential dominates both the reciprocal survival gauge
and each nonnegative scalar endpoint potential on the strict chamber. -/
theorem DiffusionFamily.IsAdmissible.appendixLyapunov_bounds
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) {n : ℕ} (rate x : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ orderedIn D.interval n) :
    (1 ≤ appendixReciprocalGauge D rate x ∧
      appendixReciprocalGauge D rate x ≤ appendixLyapunov D rate x) ∧
      ∀ i, appendixScalarPotential D (rate i) (x i) ≤ appendixLyapunov D rate x := by
  have hG := hD.one_le_appendixReciprocalGauge hAO rate x horder hr hx
  have hV (i : Fin n) : 0 ≤ appendixScalarPotential D (rate i) (x i) :=
    (hD.1.wideDrift_regularOn (hD.2 _ (hr i)) (hr i) hI).fellerPotential_nonneg
      (by simp) zero_lt_one (by simp) (hI ▸ hx.1 i)
  have hP : 1 ≤ appendixEndpointPotential D rate x :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hV i))
  refine ⟨⟨hG, ?_⟩, fun i => ?_⟩
  · exact le_mul_of_one_le_right (zero_le_one.trans hG) hP
  · have hi := Finset.single_le_sum (f := fun j => appendixScalarPotential D (rate j) (x j))
      (fun j _ => hV j) (Finset.mem_univ i)
    apply hi.trans
    exact (by dsimp [appendixEndpointPotential]; linarith :
      (∑ j, appendixScalarPotential D (rate j) (x j)) ≤ appendixEndpointPotential D rate x).trans
      (le_mul_of_one_le_left (zero_le_one.trans hP) hG)

/-- A genuine global compactly supported test agrees with the potential
on a neighborhood of each compact subset of its regular domain. -/
theorem DiffusionFamily.IsAdmissible.exists_appendixLyapunov_compactTest
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    {n : ℕ} (rate : Row n) (hr : ∀ i, 0 ≤ rate i) {K : Set (Row n)}
    (hK : IsCompact K) (hKU : K ⊆ appendixRegularDomain D rate) :
    ∃ f : Row n → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] appendixLyapunov D rate := by
  let U := appendixRegularDomain D rate
  have hU : IsOpen U := hD.isOpen_appendixRegularDomain rate hr
  obtain ⟨χ, hχ, hχc, hχU, _, V, hV, hKV, _, hχV⟩ :=
    InterlacingDiffusions.Analysis.exists_smooth_compact_plateau hU hK hKU
  let f := fun y => χ y * appendixLyapunov D rate y
  refine ⟨f, contDiff_iff_contDiffAt.mpr (fun y => ?_), ?_, fun x hx => ?_⟩
  · by_cases hy : y ∈ U
    · exact ((hχ.of_le (by norm_num) : ContDiff ℝ 2 χ).contDiffAt).mul
        (hD.appendixLyapunov_contDiffAt hI rate y hr hy)
    · have hyt : y ∉ tsupport χ := fun ht => hy (hχU ht)
      have heq : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hyt] with z hz
        simp only [f, image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact hχc.mul_right
  · filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    simp only [f, hχV hy, one_mul]

/-- A compactly localized version of the potential is an admissible bounded
derivative test for the actual vector Itô formula on each regular chart. -/
theorem DiffusionFamily.IsAdmissible.exists_appendixLyapunov_itoTest
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    {n : ℕ} (rate : Row n) (hr : ∀ i, 0 ≤ rate i) {K : Set (Row n)}
    (hK : IsCompact K) (hKU : K ⊆ appendixRegularDomain D rate) :
    ∃ (f : Row n → ℝ) (C₁ C₂ : ℝ≥0), ContDiff ℝ 2 f ∧
      (∀ x i, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ)) ∧
      (∀ x i j, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ)) ∧
      ∀ x ∈ K, f x = appendixLyapunov D rate x ∧
        appendixItoGenerator (appendixSingularDrift D rate) (appendixDiffusionCoefficient D) f x =
          n * appendixReciprocalGauge D rate x := by
  obtain ⟨f, hf, hfcomp, hlocal⟩ := hD.exists_appendixLyapunov_compactTest hI rate hr hK hKU
  obtain ⟨C₁, C₂, h₁, h₂⟩ := Analysis.vector_C2_compactSupport_derivative_bounds f hf hfcomp
  refine ⟨f,C₁,C₂,hf,h₁,h₂,fun x hx => ⟨(hlocal x hx).self_of_nhds,?_⟩⟩
  have hcoord (i : Fin n) : (fun z => f (Function.update x i z)) =ᶠ[𝓝 (x i)]
      (fun z => appendixLyapunov D rate (Function.update x i z)) := by
    apply (hlocal x hx).comp_tendsto
    simpa only [Function.update_eq_self] using
      (hasDerivAt_update x i (x i)).continuousAt.tendsto
  have hfirst (i : Fin n) : vectorPartial f i x = appendixPartial (appendixLyapunov D rate) i x :=
    (vectorPartial_eq_deriv_update f (hf.differentiable (by norm_num)) x i).trans (hcoord i).deriv_eq
  have hsecond (i : Fin n) :
      vectorSecondPartial f i i x = appendixSecondPartial (appendixLyapunov D rate) i x := by
    rw [vectorSecondPartial_diag_eq_deriv_deriv_update f hf x i, appendixSecondPartial]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hcoord i).deriv.deriv_eq
  have hσ (i : Fin n) : (appendixDiffusionCoefficient D x i)^2 = 2*D.a (x i) := by
    apply Real.sq_sqrt
    exact mul_nonneg (by norm_num) (hD.1.2.2.2 _ ((hKU hx).1 i)).le
  rw [← hD.appendixLyapunov_generator hI rate x hr (hKU hx)]
  unfold appendixItoGenerator
  simp only [hfirst, hsecond, hσ, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end MatrixBMDrift
