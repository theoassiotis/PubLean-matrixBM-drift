module

public import MatrixBMDrift.CentralSpectralTranslationWeylGamma





















/-! Source section: `OV/WeylInterlacingIntegral.lean`. -/

/-! # The theta=1 lower-row integral in the recursive Weyl formula -/

@[expose] public section WeylSourcePart68

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

def rawLowerGaps {N : ℕ} (y : Fin (N + 1) → ℝ) : Set (Fin N → ℝ) :=
  {x | ∀ i, x i < y i.castSucc ∧ y i.succ < x i}

theorem strictAnti_of_rawLowerGaps {N : ℕ} (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) (h : x ∈ rawLowerGaps y) : StrictAnti y :=
  Fin.strictAnti_iff_succ_lt.mpr (fun i => (h i).2.trans (h i).1)

theorem lower_strictAnti_of_rawLowerGaps {N : ℕ} (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) (h : x ∈ rawLowerGaps y) : StrictAnti x := by
  have hy := strictAnti_of_rawLowerGaps y x h
  intro i j hij
  have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
  exact ((h j).1.trans_le (hy.antitone hm)).trans (h i).2

theorem measurableSet_rawLowerGaps {N : ℕ} (y : Fin (N + 1) → ℝ) : MeasurableSet (rawLowerGaps y) := by
  simp only [rawLowerGaps, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter (fun i => (measurableSet_lt (measurable_pi_apply i) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply i)))

theorem measurableSet_strictAnti (N : ℕ) : MeasurableSet {x : Fin N → ℝ | StrictAnti x} := by
  change MeasurableSet {x : Fin N → ℝ | ∀ i j, i < j → x j < x i}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ => measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))))

theorem lintegral_gap_vandermonde {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    ∫⁻ x in OpenGapCoordinates y, ENNReal.ofReal |(Matrix.vandermonde x).det| =
      ENNReal.ofReal (|(Matrix.vandermonde y.x).det| / (N.factorial : ℝ)) := by
  have hD : 0 < |(Matrix.vandermonde y.x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hy.injective)
  have hF : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hc : 0 < (N.factorial : ℝ) / |(Matrix.vandermonde y.x).det| := div_pos hF hD
  have hd (x : Fin N → ℝ) : dixonAndersonDensityReal 1 y.x x =
      ((N.factorial : ℝ) / |(Matrix.vandermonde y.x).det|) * |(Matrix.vandermonde x).det| := by
    norm_num [dixonAndersonDensityReal, Real.Gamma_nat_eq_factorial, Real.rpow_neg_one, div_eq_mul_inv]
  have he := dixonAndersonDensity_normalized 1 zero_lt_one y hy
  rw [← open_closed_gap_restrict] at he
  simp_rw [hd, ENNReal.ofReal_mul hc.le] at he
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  calc
    _ = (ENNReal.ofReal ((N.factorial : ℝ) / |(Matrix.vandermonde y.x).det|))⁻¹ *
        (ENNReal.ofReal ((N.factorial : ℝ) / |(Matrix.vandermonde y.x).det|) *
          ∫⁻ x in OpenGapCoordinates y, ENNReal.ofReal |(Matrix.vandermonde x).det|) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by
      rw [he, mul_one, ← ENNReal.ofReal_inv_of_pos hc, inv_div]

/-- Unsorted and colliding top rows contribute zero. This form is convenient
for Tonelli on raw coordinate spaces. -/
theorem lintegral_rawLowerGaps_vandermonde {N : ℕ} (y : Fin (N + 1) → ℝ) :
    ∫⁻ x in rawLowerGaps y, ENNReal.ofReal |(Matrix.vandermonde x).det| =
      ({u : Fin (N + 1) → ℝ | StrictAnti u}).indicator
        (fun u => ENNReal.ofReal (|(Matrix.vandermonde u).det| / (N.factorial : ℝ))) y := by
  by_cases hy : StrictAnti y
  · rw [Set.indicator_of_mem hy]
    exact lintegral_gap_vandermonde (⟨y,hy.antitone⟩ : Tuple (N + 1)) hy
  · rw [Set.indicator_of_notMem hy]
    have he : rawLowerGaps y = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => hy (strictAnti_of_rawLowerGaps y x hx))
    rw [he, setLIntegral_empty]

end OV.Orbital


end WeylSourcePart68

/-! Source section: `OV/WeylTonelli.lean`. -/

/-! # Integrating the reverse interlacing chart in both orders -/

@[expose] public section WeylSourcePart69

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

noncomputable def vandermondeNN {N : ℕ} (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(Matrix.vandermonde x).det|

theorem measurable_vandermondeNN (N : ℕ) : Measurable (@vandermondeNN N) := by
  unfold vandermondeNN
  simp_rw [abs_det_vandermonde]
  fun_prop

theorem vandermondeNN_ne_top {N : ℕ} (x : Fin N → ℝ) : vandermondeNN x ≠ ⊤ := ENNReal.ofReal_ne_top

theorem vandermondeNN_pos {N : ℕ} (x : Fin N → ℝ) (hx : StrictAnti x) : 0 < vandermondeNN x :=
  ENNReal.ofReal_pos.mpr (abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective))

theorem measurableSet_jointGaps (N : ℕ) :
    MeasurableSet {p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) | p.1 ∈ rawLowerGaps p.2} := by
  have hx (i : Fin N) : Measurable (fun p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hy (j : Fin (N + 1)) : Measurable (fun p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  change MeasurableSet {p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) |
    ∀ i, p.1 i < p.2 i.castSucc ∧ p.2 i.succ < p.1 i}
  simp only [ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter (fun i : Fin N =>
    (measurableSet_lt (hx i) (hy i.castSucc)).inter
      (measurableSet_lt (hy i.succ) (hx i)))

/-- The interlacing double integral, with the lower Vandermonde integrated out.
The formulation on raw spaces makes collision and ordering boundaries explicit. -/
theorem lintegral_interlacing_switch (N : ℕ)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : Fin N → ℝ, ∫⁻ y : Fin (N + 1) → ℝ,
      (rawLowerGaps y).indicator (fun x => vandermondeNN x * (vandermondeNN y * f y)) x =
      ∫⁻ y in {y : Fin (N + 1) → ℝ | StrictAnti y},
        ENNReal.ofReal (1 / (N.factorial : ℝ)) * (vandermondeNN y ^ 2 * f y) := by
  have hD := measurable_vandermondeNN
  have hjoint : Measurable (fun p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) =>
      (rawLowerGaps p.2).indicator (fun x => vandermondeNN x * (vandermondeNN p.2 * f p.2)) p.1) := by
    exact ((hD N).comp measurable_fst |>.mul (((hD (N + 1)).mul hf).comp measurable_snd)).indicator
      (measurableSet_jointGaps N)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  rw [← lintegral_indicator (measurableSet_strictAnti (N + 1))]
  apply lintegral_congr
  intro y
  rw [lintegral_indicator (measurableSet_rawLowerGaps y),
    lintegral_mul_const _ (hD N)]
  have he : (∫⁻ x in rawLowerGaps y, vandermondeNN x) =
      ({u : Fin (N + 1) → ℝ | StrictAnti u}).indicator
        (fun u => ENNReal.ofReal (|(Matrix.vandermonde u).det| / (N.factorial : ℝ))) y :=
    lintegral_rawLowerGaps_vandermonde y
  rw [he]
  by_cases hy : StrictAnti y
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    unfold vandermondeNN
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos N : (0 : ℝ) < (N.factorial : ℝ)),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos N : (0 : ℝ) < (N.factorial : ℝ))]
    simp only [ENNReal.ofReal_one, div_eq_mul_inv]
    ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

end OV.Orbital


end WeylSourcePart69

/-! Source section: `OV/WeylSpectralStep.lean`. -/

/-! # The induction step for entry-normalized Weyl integration -/

@[expose] public section WeylSourcePart70

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

noncomputable def rawDiagonal {N : ℕ} (x : Fin N → ℝ) : Hermitian N :=
  ⟨Matrix.diagonal (fun i => (x i : ℂ)), Matrix.isHermitian_diagonal_iff.mpr
    (fun _ => by simp [IsSelfAdjoint])⟩

theorem rawDiagonal_tuple {N : ℕ} (x : Tuple N) : rawDiagonal x.x = diagonal x := rfl

theorem continuous_rawDiagonal (N : ℕ) : Continuous (@rawDiagonal N) := by
  apply Continuous.subtype_mk
  exact (continuous_pi (fun i => Complex.continuous_ofReal.comp (continuous_apply i))).matrix_diagonal

noncomputable def spectralBorderIntegral {N : ℕ}
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (x : Fin N → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (rawDiagonal x) v t)).x

theorem measurable_spectralBorderIntegral {N : ℕ}
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (spectralBorderIntegral f) := by
  have hp : Measurable (fun p : (Fin N → ℝ) × ((Fin N → ℂ) × ℝ) =>
      f (eigenvalues (borderHermitian (rawDiagonal p.1) p.2.1 p.2.2)).x) :=
    hf.comp (Tuple.measurable_x.comp ((measurable_eigenvalues (N + 1)).comp
      ((continuous_borderHermitian N).measurable.comp
        (((continuous_rawDiagonal N).measurable.comp measurable_fst).prodMk measurable_snd))))
  have h : Measurable (fun x : Fin N → ℝ =>
      ∫⁻ p : (Fin N → ℂ) × ℝ, f (eigenvalues (borderHermitian (rawDiagonal x) p.1 p.2)).x) := hp.lintegral_prod_right
  have he (x : Fin N → ℝ) :
      (∫⁻ p : (Fin N → ℂ) × ℝ, f (eigenvalues (borderHermitian (rawDiagonal x) p.1 p.2)).x) =
        spectralBorderIntegral f x := lintegral_prod _ (hp.comp measurable_prodMk_left).aemeasurable
  simpa only [he] using h

theorem vandermondeNN_square_mul_ratio {N : ℕ} (x : Fin N → ℝ) (hx : StrictAnti x)
    (y : Fin (N + 1) → ℝ) (b : ℝ≥0∞) :
    vandermondeNN x ^ 2 *
      (ENNReal.ofReal (|(Matrix.vandermonde y).det| / |(Matrix.vandermonde x).det|) * b) =
        vandermondeNN x * (vandermondeNN y * b) := by
  have hx0 : 0 < |(Matrix.vandermonde x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)
  rw [ENNReal.ofReal_div_of_pos hx0, div_eq_mul_inv]
  change vandermondeNN x ^ 2 * (vandermondeNN y * (vandermondeNN x)⁻¹ * b) = _
  calc
    _ = ((vandermondeNN x)⁻¹ * vandermondeNN x) * (vandermondeNN x * (vandermondeNN y * b)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (vandermondeNN_pos x hx).ne' (vandermondeNN_ne_top x), one_mul]

theorem spectralBorderIntegral_weighted {N : ℕ}
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) (x : Fin N → ℝ) :
    ({x : Fin N → ℝ | StrictAnti x}).indicator
      (fun x => vandermondeNN x ^ 2 * spectralBorderIntegral f x) x =
      (ENNReal.ofReal Real.pi)^N * ∫⁻ y : Fin (N + 1) → ℝ,
        (rawLowerGaps y).indicator (fun x => vandermondeNN x * (vandermondeNN y * f y)) x := by
  by_cases hx : StrictAnti x
  · rw [Set.indicator_of_mem hx]
    let xt : Tuple N := ⟨x, hx.antitone⟩
    have he := lintegral_border_diagonal xt hx f hf
    change spectralBorderIntegral f x = _ at he
    rw [he, ← mul_assoc, mul_comm (vandermondeNN x ^ 2), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (vandermondeNN_ne_top x))]
    rw [← lintegral_indicator (isOpen_upperGapCoordinates xt).measurableSet]
    apply lintegral_congr
    intro y
    by_cases hg : x ∈ rawLowerGaps y
    · have hu : y ∈ UpperGapCoordinates xt := hg
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem hu]
      exact vandermondeNN_square_mul_ratio x hx y (f y)
    · have hu : y ∉ UpperGapCoordinates xt := hg
      simp only [Set.indicator_of_notMem hg, Set.indicator_of_notMem hu]
  · rw [Set.indicator_of_notMem hx]
    have he (y : Fin (N + 1) → ℝ) : x ∉ rawLowerGaps y :=
      fun h => hx (lower_strictAnti_of_rawLowerGaps y x h)
    simp only [Set.indicator_of_notMem (he _), lintegral_zero, mul_zero]

theorem lintegral_spectralBorderIntegral (N : ℕ)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in {x : Fin N → ℝ | StrictAnti x}, vandermondeNN x ^ 2 * spectralBorderIntegral f x =
      ((ENNReal.ofReal Real.pi)^N * ENNReal.ofReal (1 / (N.factorial : ℝ))) *
        ∫⁻ y in {y : Fin (N + 1) → ℝ | StrictAnti y}, vandermondeNN y ^ 2 * f y := by
  rw [← lintegral_indicator (measurableSet_strictAnti N)]
  simp_rw [spectralBorderIntegral_weighted f hf]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_interlacing_switch N f hf,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]

end OV.MatrixModel


end WeylSourcePart70

/-! Source section: `OV/WeylSpectralFormula.lean`. -/

/-! # Weyl integration for independently normalized Hermitian entries

There is no unspecified Haar/Lebesgue scalar: the real diagonal and planar
complex upper entries carry their usual Lebesgue measures. The decreasing
chamber has multiplicity one.
-/

@[expose] public section WeylSourcePart71

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

noncomputable def weylConstant : ℕ → ℝ≥0∞
  | 0 => 1
  | N + 1 => weylConstant N * ((ENNReal.ofReal Real.pi)^N * ENNReal.ofReal (1 / (N.factorial : ℝ)))

@[simp] theorem weylConstant_zero : weylConstant 0 = 1 := rfl

@[simp] theorem weylConstant_succ (N : ℕ) : weylConstant (N + 1) =
    weylConstant N * ((ENNReal.ofReal Real.pi)^N * ENNReal.ofReal (1 / (N.factorial : ℝ))) := rfl

theorem weylConstant_pos (N : ℕ) : 0 < weylConstant N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [weylConstant_succ]
    exact ENNReal.mul_pos_iff.mpr ⟨ih, ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr Real.pi_pos) _,
       ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by exact_mod_cast Nat.factorial_pos N))⟩⟩

theorem weylConstant_ne_top (N : ℕ) : weylConstant N ≠ ⊤ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [weylConstant_succ]
    exact ENNReal.mul_ne_top ih (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)

theorem hermitianLebesgue_zero : hermitianLebesgue 0 = Measure.dirac (rawDiagonal (0 : Fin 0 → ℝ)) := by
  let : IsEmpty (StrictUpperIndex 0) := ⟨fun i => Fin.elim0 i.val.1⟩
  rw [hermitianLebesgue, hermitianEntryVolume, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ),
    Measure.volume_pi_eq_dirac (0 : StrictUpperIndex 0 → ℂ), Measure.dirac_prod_dirac,
    Measure.map_dirac' (continuous_fromEntryCoordinates 0).measurable]
  congr 1
  apply Subtype.ext
  ext i
  exact Fin.elim0 i

/-- Spectral Weyl integration, including arbitrary nonnegative Borel tests.
Repeated spectra are included on the matrix side; the theorem shows their
Lebesgue measure is zero, rather than assuming simple spectrum. -/
theorem lintegral_hermitianLebesgue_spectrum (N : ℕ)
    (f : (Fin N → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ A, f (eigenvalues A).x ∂hermitianLebesgue N =
      weylConstant N * ∫⁻ x in {x : Fin N → ℝ | StrictAnti x}, vandermondeNN x ^ 2 * f x := by
  induction N with
  | zero =>
    have hs : {x : Fin 0 → ℝ | StrictAnti x} = Set.univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro i
      exact Fin.elim0 i
    rw [hermitianLebesgue_zero, lintegral_dirac]
    rw [weylConstant_zero, hs, Measure.restrict_univ, one_mul,
      Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
    simp only [vandermondeNN, Matrix.det_isEmpty, abs_one, ENNReal.ofReal_one, one_pow, one_mul]
    rw [lintegral_dirac]
    congr 1
    exact Subsingleton.elim _ _
  | succ N ih =>
    have hspec : Measurable (fun A : Hermitian (N + 1) => f (eigenvalues A).x) :=
      hf.comp (Tuple.measurable_x.comp (measurable_eigenvalues (N + 1)))
    rw [lintegral_hermitianLebesgue_border N _ hspec]
    have he (A : Hermitian N) :
        (∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian A v t)).x) =
          spectralBorderIntegral f (eigenvalues A).x := lintegral_border_eq_diagonal A f hf
    simp_rw [he]
    rw [ih _ (measurable_spectralBorderIntegral f hf), lintegral_spectralBorderIntegral N f hf,
      weylConstant_succ]
    simp only [mul_assoc]

/-- Exact raw ordered-eigenvalue pushforward. -/
theorem hermitianLebesgue_map_spectrum (N : ℕ) :
    (hermitianLebesgue N).map (fun A => (eigenvalues A).x) =
      weylConstant N • ((volume : Measure (Fin N → ℝ)).restrict {x | StrictAnti x}).withDensity
        (fun x => vandermondeNN x ^ 2) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hspec : Measurable (fun A : Hermitian N => (eigenvalues A).x) :=
    Tuple.measurable_x.comp (measurable_eigenvalues N)
  rw [lintegral_map hf hspec,
    lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
      ((measurable_vandermondeNN N).pow_const 2) hf]
  simpa only [smul_eq_mul, Pi.mul_apply] using lintegral_hermitianLebesgue_spectrum N f hf

end OV.MatrixModel


end WeylSourcePart71

/-! Source section: `OV/WeylConstant.lean`. -/

/-! # Explicit normalization of the decreasing-chamber Weyl formula -/

@[expose] public section WeylSourcePart72

open MeasureTheory Finset
open scoped ENNReal

namespace OV.MatrixModel

theorem weylConstant_eq_product (N : ℕ) :
    weylConstant N = ∏ k ∈ Finset.range N,
      (ENNReal.ofReal Real.pi)^k * ENNReal.ofReal (1 / (k.factorial : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [weylConstant_succ, Finset.prod_range_succ, ih]


theorem weylConstant_eq (N : ℕ) :
    weylConstant N = ENNReal.ofReal
      (Real.pi ^ (N * (N - 1) / 2) / (∏ k ∈ Finset.range N, (k.factorial : ℝ))) := by
  rw [weylConstant_eq_product]
  have hk (k : ℕ) : (ENNReal.ofReal Real.pi)^k * ENNReal.ofReal (1 / (k.factorial : ℝ)) =
      ENNReal.ofReal (Real.pi^k / (k.factorial : ℝ)) := by
    have hF : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [ENNReal.ofReal_div_of_pos hF, ENNReal.ofReal_div_of_pos hF,
      ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_one, div_eq_mul_inv, one_mul]
    rfl
  simp_rw [hk]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => div_nonneg (pow_nonneg Real.pi_pos.le _) (by positivity)),
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]

end OV.MatrixModel


end WeylSourcePart72
