module

public import MatrixBMDrift.BesqVandermonde
public import MatrixBMDrift.GaussianTilt

/-! The conservative Vandermonde transform of the literal positive-time BESQ
Karlin--McGregor density on the positive chamber subtype. Identification
with a matrix path law is a separate statement. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace MatrixBMDrift

/-- Coordinate Lebesgue measure on the positive ordered chamber. -/
def positiveChamberVolume (n : ℕ) : Measure (Chamber n) :=
  (volume : Measure (Row n)).comap (Subtype.val : Chamber n → Row n)

private theorem positiveChamberEmbedding (n : ℕ) :
    MeasurableEmbedding (Subtype.val : Chamber n → Row n) :=
  MeasurableEmbedding.subtype_coe (isOpen_orderedIn isOpen_Ioi).measurableSet

theorem positiveChamberVolume_map (n : ℕ) :
    (positiveChamberVolume n).map (Subtype.val : Chamber n → Row n) =
      volume.restrict (positiveChamber n) := by
  rw [positiveChamberVolume, (positiveChamberEmbedding n).map_comap, Subtype.range_coe]

instance sigmaFinite_positiveChamberVolume (n : ℕ) : SigmaFinite (positiveChamberVolume n) := by
  apply SigmaFinite.of_map (positiveChamberVolume n) measurable_subtype_coe.aemeasurable
  rw [positiveChamberVolume_map]
  infer_instance

theorem lintegral_positiveChamberVolume (n : ℕ) (f : Row n → ℝ≥0∞) :
    (∫⁻ y : Chamber n, f y.val ∂positiveChamberVolume n) =
      ∫⁻ y in positiveChamber n, f y :=
  lintegral_subtype_comap (isOpen_orderedIn isOpen_Ioi).measurableSet f

/-- The literal BESQ Karlin--McGregor density kernel at positive times. -/
def besqKMPositive (n : ℕ) (ν : ℝ) (t : Time) : Kernel (Chamber n) (Chamber n) :=
  Kernel.withDensity (Kernel.const (Chamber n) (positiveChamberVolume n))
    (fun x y => ENNReal.ofReal ((Matrix.of fun i j => besqDensity ν t (x.val i) (y.val j)).det))

theorem measurable_besqKMPositive_density (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (t : Time) :
    Measurable (Function.uncurry (fun x y : Chamber n => ENNReal.ofReal
      ((Matrix.of fun i j => besqDensity ν t (x.val i) (y.val j)).det))) := by
  change Measurable (fun p : Chamber n × Chamber n => ENNReal.ofReal
    ((Matrix.of fun i j => besqDensity ν t (p.1.val i) (p.2.val j)).det))
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun p : Chamber n × Chamber n => besqDensity ν t (p.1.val i) (p.2.val j))
  have hi : Continuous (fun p : Chamber n × Chamber n => p.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hj : Continuous (fun p : Chamber n × Chamber n => p.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  exact (continuous_uncurry_besqDensity hν t).comp (hi.prodMk hj)

theorem besqKMPositive_apply (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (t : Time) (x : Chamber n) :
    besqKMPositive n ν t x = (positiveChamberVolume n).withDensity
      (fun y => ENNReal.ofReal ((Matrix.of fun i j => besqDensity ν t (x.val i) (y.val j)).det)) := by
  rw [besqKMPositive, Kernel.withDensity_apply _ (measurable_besqKMPositive_density n hν t)]
  rfl

instance isSFiniteKernel_besqKMPositive (n : ℕ) (ν : ℝ) (t : Time) :
    IsSFiniteKernel (besqKMPositive n ν t) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x y
  exact ENNReal.ofReal_ne_top

/-- The positive finite chamber Vandermonde. -/
def positiveChamberVandermonde (n : ℕ) (x : Chamber n) : ℝ≥0∞ :=
  ENNReal.ofReal (InterlacingDiffusions.vandermonde x.val)

theorem measurable_positiveChamberVandermonde (n : ℕ) :
    Measurable (positiveChamberVandermonde n) :=
  (InterlacingDiffusions.continuous_vandermonde.measurable.comp measurable_subtype_coe).ennreal_ofReal

theorem positiveChamberVandermonde_pos_finite (n : ℕ) (x : Chamber n) :
    0 < positiveChamberVandermonde n x ∧ positiveChamberVandermonde n x < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (InterlacingDiffusions.vandermonde_pos x.property.2),
    ENNReal.ofReal_lt_top⟩

/-- The proved harmonicity identity as a nonnegative kernel eigenintegral. -/
theorem besqKMPositive_vandermonde_harmonic (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x : Chamber n) :
    (∫⁻ y, positiveChamberVandermonde n y ∂besqKMPositive n ν t x) =
      positiveChamberVandermonde n x := by
  change (∫⁻ y, positiveChamberVandermonde n y ∂Kernel.withDensity
    (Kernel.const (Chamber n) (positiveChamberVolume n)) _ x) = _
  rw [Kernel.lintegral_withDensity _ (measurable_besqKMPositive_density n hν t) x
    (measurable_positiveChamberVandermonde n)]
  change (∫⁻ y : Chamber n,
    ENNReal.ofReal ((Matrix.of fun i j => besqDensity ν t (x.val i) (y.val j)).det) *
      ENNReal.ofReal (InterlacingDiffusions.vandermonde y.val) ∂positiveChamberVolume n) = _
  rw [lintegral_positiveChamberVolume n (fun y : Row n =>
    ENNReal.ofReal ((Matrix.of fun i j => besqDensity ν t (x.val i) (y j)).det) *
      ENNReal.ofReal (InterlacingDiffusions.vandermonde y))]
  have hn : 0 ≤ᵐ[volume.restrict (positiveChamber n)] (fun y : Row n =>
      (Matrix.of fun i j => besqDensity ν t (x.val i) (y j)).det *
        InterlacingDiffusions.vandermonde y) := by
    filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    exact mul_nonneg
      (det_besqDensity_pos hν t ht x.val y x.property.2 hy.2 x.property.1 hy.1).le
      (InterlacingDiffusions.vandermonde_pos hy.2).le
  have heq : (fun y : Row n =>
      ENNReal.ofReal ((Matrix.of fun i j => besqDensity ν t (x.val i) (y j)).det) *
        ENNReal.ofReal (InterlacingDiffusions.vandermonde y)) =ᵐ[volume.restrict (positiveChamber n)]
      (fun y => ENNReal.ofReal ((Matrix.of fun i j => besqDensity ν t (x.val i) (y j)).det *
        InterlacingDiffusions.vandermonde y)) := by
    filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    exact (ENNReal.ofReal_mul
      (det_besqDensity_pos hν t ht x.val y x.property.2 hy.2 x.property.1 hy.1).le).symm
  rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_besqDensity_det_mul_vandermonde hν t ht x.val (fun i => (x.property.1 i).le)) hn,
    integral_besqDensity_det_mul_vandermonde hν t ht x.val (fun i => (x.property.1 i).le)]
  rfl

/-- The central positive-time chamber h-transform. -/
def besqVandermondeKernel (n : ℕ) (ν : ℝ) (t : Time) : Kernel (Chamber n) (Chamber n) :=
  InterlacingDiffusions.hTransform (besqKMPositive n ν t) 1 (positiveChamberVandermonde n)

/-- The central chamber transform is conservative. -/
theorem isMarkovKernel_besqVandermondeKernel (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) : IsMarkovKernel (besqVandermondeKernel n ν t) := by
  apply InterlacingDiffusions.isMarkovKernel_hTransform_of_eigen (besqKMPositive n ν t)
    (measurable_positiveChamberVandermonde n) (positiveChamberVandermonde_pos_finite n)
    (by simp)
  intro x
  simpa using besqKMPositive_vandermonde_harmonic n hν t ht x

/-- The h-transform has exactly the central determinant ratio as its density. -/
theorem besqVandermondeKernel_apply {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x : Chamber n) :
    besqVandermondeKernel n ν t x = (positiveChamberVolume n).withDensity
      (fun y : Chamber n => ENNReal.ofReal
        (((Matrix.of fun i j => besqDensity ν t (x.val i) (y.val j)).det *
          InterlacingDiffusions.vandermonde y.val) / InterlacingDiffusions.vandermonde x.val)) := by
  rw [besqVandermondeKernel, InterlacingDiffusions.hTransform, InterlacingDiffusions.weightedKernel,
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight
      (measurable_positiveChamberVandermonde n) (measurable_positiveChamberVandermonde n) _),
    besqKMPositive_apply n hν t x]
  simp only [inv_one, one_mul]
  rw [← withDensity_mul _ (measurable_besqKMPositive_density n hν t).of_uncurry_left
    ((measurable_positiveChamberVandermonde n).div_const _)]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  simp only [Pi.mul_apply, positiveChamberVandermonde]
  rw [ENNReal.ofReal_div_of_pos (InterlacingDiffusions.vandermonde_pos x.property.2),
    ENNReal.ofReal_mul
      (det_besqDensity_pos hν t ht x.val y.val x.property.2 y.property.2 x.property.1 y.property.1).le,
    mul_div_assoc]

/-- Exact receiving bridge: after inclusion into the ambient row space, the
conservative chamber h-transform has the paper's central spectral density. -/
theorem besqVandermondeKernel_map_hasDensityOn {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x : Chamber n) :
    HasDensityOn ((besqVandermondeKernel n ν t x).map (Subtype.val : Chamber n → Row n))
      volume (positiveChamber n) (centralSpectralDensity ν t x.val) := by
  let q : Row n → ℝ := fun y =>
    ((Matrix.of fun i j => besqDensity ν t (x.val i) (y j)).det *
      InterlacingDiffusions.vandermonde y) / InterlacingDiffusions.vandermonde x.val
  have hd : Continuous (fun y : Row n =>
      (Matrix.of fun i j => besqDensity ν t (x.val i) (y j)).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_besqDensity hν t (x.val i)).comp (continuous_apply j)
  have hq : Measurable q :=
    ((hd.mul InterlacingDiffusions.continuous_vandermonde).div_const _).measurable
  have hp : ∀ᵐ y ∂volume.restrict (positiveChamber n), 0 ≤ q y := by
    filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    exact (div_pos (mul_pos
      (det_besqDensity_pos hν t ht x.val y x.property.2 hy.2 x.property.1 hy.1)
      (InterlacingDiffusions.vandermonde_pos hy.2))
      (InterlacingDiffusions.vandermonde_pos x.property.2)).le
  have hm : (besqVandermondeKernel n ν t x).map (Subtype.val : Chamber n → Row n) =
      densityOn volume (positiveChamber n) q := by
    rw [besqVandermondeKernel_apply hν t ht x,
      map_withDensity_comp (positiveChamberVolume n) _ measurable_subtype_coe
        (fun y => ENNReal.ofReal (q y)) hq.ennreal_ofReal,
      positiveChamberVolume_map]
    rfl
  refine (show HasDensityOn _ volume (positiveChamber n) q from ⟨hq.aemeasurable, hp, hm⟩).congr_ae ?_
  filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
  exact (centralSpectralDensity_eq_vandermonde_ratio ν t x.property.2 hy.2).symm

end MatrixBMDrift
