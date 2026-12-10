module

public import MatrixBMDrift.AppendixBBesqSpatialStrictStartKernel
public import MatrixBMDrift.Section5BesqDriftedExitKernel

/-! The actual evolved Gibbs array from a deterministic strict positive top
row is the same alternating determinant ensemble with transition terminal tests. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

/-- The literal strict-start Section-3 transition density. -/
def besqStrictStartTopDensity {n : ℕ} (δ : ℝ) (μ : Row n)
    (t : Time) (z y : Row n) : ℝ :=
  generalConditionedDensity (besselPhi (δ/2-1)) (besqDensity (δ/2-1))
    (fun i => μ i/2) t z y

theorem besqStrictStartTopDensity_pos {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (ht : 0 < t)
    (z : Chamber n) {y : Row n} (hy : y ∈ positiveChamber n) :
    0 < besqStrictStartTopDensity δ μ.val t z.val y := by
  have hν : 0 ≤ δ/2-1 := by linarith
  have hrate : StrictMono (fun i => μ.val i/2) := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0 ≤ μ.val i/2 := div_nonneg (μ.property.1 i) (by norm_num)
  exact mul_pos (mul_pos (Real.exp_pos _) (div_pos
    (determinantH_besselPhi_pos hν _ y hrate hy.2 hr0 hy.1)
    (determinantH_besselPhi_pos hν _ z.val hrate z.property.2 hr0 z.property.1)))
    (det_besqDensity_pos hν t ht z.val y z.property.2 hy.2 z.property.1 hy.1)

/-- The actual positive-time top transition law from a strict positive row. -/
def besqStrictStartTopLaw {n : ℕ} (δ : ℝ) (μ : ClosedChamber n)
    (t : Time) (z : Chamber n) : Measure (Row n) :=
  densityOn volume (positiveChamber n) (besqStrictStartTopDensity δ μ.val t z.val)

theorem besqStrictStartTopDensity_eq_spectral {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (z : Chamber n)
    {y : Row n} (hy : y ∈ positiveChamber n) :
    besqStrictStartTopDensity δ μ.val t z.val y = driftSpectralDensity (δ/2-1) μ.val t z.val y :=
  generalConditionedDensity_besq_eq_driftSpectralDensity (by linarith) μ hμ t z.property hy

theorem continuous_besqStrictStartTopDensity {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : Row n) (t : Time) (z : Row n) : Continuous (besqStrictStartTopDensity δ μ t z) := by
  have hν : 0 ≤ δ/2-1 := by linarith
  have hA : Continuous (fun y : Row n => Matrix.of fun i k : Fin n =>
      besselPhi (δ/2-1) (μ i/2) (y k)) :=
    continuous_pi fun i => continuous_pi fun k =>
      (contDiff_besselPhi hν (μ i/2)).continuous.comp (continuous_apply k)
  have hQ : Continuous (fun y : Row n => Matrix.of fun i k : Fin n =>
      besqDensity (δ/2-1) t (z i) (y k)) :=
    continuous_pi fun i => continuous_pi fun k =>
      (continuous_besqDensity hν t (z i)).comp (continuous_apply k)
  exact (continuous_const.mul (hA.matrix_det.div_const _)).mul hQ.matrix_det

/-- The density-defined law is exactly the original conditioned transition
for every original spectral semigroup, not a replacement model. -/
theorem besqStrictStartTopLaw_eq_kernel {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (ht : 0 < t) (z : Chamber n)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val)) :
    besqStrictStartTopLaw δ μ t z = Q.kernel t z.val := by
  symm
  exact ((hQ z.val z.property t ht).congr_ae
    ((ae_restrict_mem (measurableSet_positiveChamber n)).mono fun y hy =>
      (besqStrictStartTopDensity_eq_spectral δ hδ μ hμ t z hy).symm)).2.2

theorem besqStrictStartTopLaw_probability {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (ht : 0 < t) (z : Chamber n) :
    IsProbabilityMeasure (besqStrictStartTopLaw δ μ t z) := by
  obtain ⟨Q,hQ⟩ := exists_besqDrift_semigroup_density (by linarith : 0 ≤ δ/2-1) μ hμ
  rw [besqStrictStartTopLaw_eq_kernel δ hδ μ hμ t ht z Q hQ]
  letI := Q.isMarkov t
  infer_instance

theorem besqStrictStartTopLaw_support {n : ℕ} (δ : ℝ) (μ : ClosedChamber n)
    (t : Time) (z : Chamber n) :
    besqStrictStartTopLaw δ μ t z (positiveChamber n)ᶜ = 0 := by
  rw [besqStrictStartTopLaw,densityOn,withDensity_apply _ (measurableSet_positiveChamber n).compl,
    Measure.restrict_restrict (measurableSet_positiveChamber n).compl,compl_inter_self,
    Measure.restrict_empty,lintegral_zero_measure]

theorem besqStrictStartTopDensity_nonneg_ae {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (ht : 0 < t) (z : Chamber n) :
    ∀ᵐ y ∂volume.restrict (positiveChamber n), 0 ≤ besqStrictStartTopDensity δ μ.val t z.val y := by
  obtain ⟨Q,hQ⟩ := exists_besqDrift_semigroup_density (by linarith : 0 ≤ δ/2-1) μ hμ
  filter_upwards [(hQ z.val z.property t ht).2.1,
    ae_restrict_mem (measurableSet_positiveChamber n)] with y hy hmem
  rw [besqStrictStartTopDensity_eq_spectral δ hδ μ hμ t z hmem]
  exact hy

/-- The actual evolved Gibbs law from deterministic strict top z. -/
def besqStrictStartArrayLaw {n : ℕ} (hn : 0 < n) (δ : ℝ) (μ : ClosedChamber n)
    (t : Time) (z : Chamber n) : Measure (HalfArray n) :=
  gibbsLaw hn (fun u => 2*u) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)
    (besqStrictStartTopLaw δ μ t z)

theorem besqStrictStartArrayLaw_probability_and_top {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (z : Chamber n) :
    IsProbabilityMeasure (besqStrictStartArrayLaw hn δ μ t z) ∧
    (besqStrictStartArrayLaw hn δ μ t z).map (topRow hn) = besqStrictStartTopLaw δ μ t z := by
  letI := besqStrictStartTopLaw_probability δ hδ μ hμ t ht z
  exact besqGibbs_isProbabilityMeasure_and_top_marginal hn δ hδ μ hμ _
    (besqStrictStartTopLaw_support δ μ t z)

/-- The new terminal determinant, with every positive starting coordinate. -/
def besqStrictStartArrayTerminal {n : ℕ} (hn : 0 < n) (δ : ℝ) (μ : Row n)
    (t : Time) (z : Row n) (x : HalfArray n) : ℝ :=
  (Matrix.of fun i k : Fin n => besqStrictStartTerminalScalar (δ/2-1)
    (μ ⟨n-1,by omega⟩/2) t (z i) (topRow hn x k)).det

/-- The exact strict-source normalization of the Gibbs determinant product. -/
def besqStrictStartArrayConstant {n : ℕ} (δ : ℝ) (μ : Row n) (t : Time) (z : Row n) : ℝ :=
  Real.exp (-(∑ i, μ i/2)*(t:ℝ)) * crossBlockVandermonde (fun i => μ i/2) /
    determinantH (besselPhi (δ/2-1)) (fun i => μ i/2) z

theorem besqStrictStartArrayConstant_pos {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (z : Chamber n) :
    0 < besqStrictStartArrayConstant δ μ.val t z.val := by
  exact div_pos (mul_pos (Real.exp_pos _) (crossBlockVandermonde_pos
    (hμ.div_const (by norm_num))))
    (determinantH_besselPhi_pos (by linarith) _ z.val (hμ.div_const (by norm_num))
      z.property.2 (fun i => div_nonneg (μ.property.1 i) (by norm_num)) z.property.1)

/-- Literal continuous determinant-product density on the independent
positive ordered-row carrier. -/
def besqStrictStartArrayDeterminantalDensity {n : ℕ} (hn : 0 < n) (δ : ℝ)
    (μ : ClosedChamber n) (t : Time) (z : Chamber n) (x : HalfArray n) : ℝ :=
  besqStrictStartArrayConstant δ μ.val t z.val * besqStrictStartArrayTerminal hn δ μ.val t z.val x *
    ∏ j ∈ Finset.range (n-1), arrayLayerDeterminant (fun u => 2*u) (fun _ => δ)
      (besselPhi (δ/2-1)) (gibbsParameter (fun i => μ.val i/2)) x j

theorem besqStrictStartArrayDensity_eq_product {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (z : Chamber n) {x : HalfArray n} (hx : InHalfArray x)
    (hsep : ArrayAdjacentSeparated x) :
    besqStrictStartTopDensity δ μ.val t z.val (topRow hn x) *
      gibbsDensity hn (fun u => 2*u) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2) x =
        besqStrictStartArrayDeterminantalDensity hn δ μ t z x := by
  have htop := topRow_mem_positiveChamber hn hx.1
  have hH := (determinantH_besselPhi_pos (by linarith : 0 ≤ δ/2-1)
    (fun i => μ.val i/2) (topRow hn x) (hμ.div_const (by norm_num)) htop.2
    (fun i => div_nonneg (μ.property.1 i) (by norm_num)) htop.1).ne'
  have hterm : besqStrictStartArrayTerminal hn δ μ.val t z.val x =
      (∏ k, besselPhi (δ/2-1) (μ.val ⟨n-1,by omega⟩/2) (topRow hn x k)) *
        (Matrix.of fun i k : Fin n => besqDensity (δ/2-1) t (z.val i) (topRow hn x k)).det := by
    unfold besqStrictStartArrayTerminal besqStrictStartTerminalScalar
    simpa only [Matrix.of_apply,mul_comm] using Matrix.det_mul_row
      (fun k => besselPhi (δ/2-1) (μ.val ⟨n-1,by omega⟩/2) (topRow hn x k))
      (Matrix.of fun i k : Fin n => besqDensity (δ/2-1) t (z.val i) (topRow hn x k))
  rw [besqStrictStartTopDensity,generalConditionedDensity,gibbsDensity_eq_product,
    gibbsInteractionProduct_eq_arrayLayerDeterminants _ _ _ _ hx hsep]
  unfold besqStrictStartArrayDeterminantalDensity
  rw [hterm]
  unfold besqStrictStartArrayConstant
  generalize hden : determinantH (besselPhi (δ/2-1))
    (fun i => μ.val i/2) (topRow hn x) = H at *
  field_simp [hH]

end MatrixBMDrift.AppendixB
