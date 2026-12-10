module

public import MatrixBMDrift.OneColumnCentralSpectrum
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal

namespace MatrixBMDrift

private def oneClosedRow (r : ℝ) : ClosedChamber 1 :=
  ⟨fun _ => max 0 r, ⟨fun _ => le_max_left _ _, monotone_const⟩⟩

private theorem continuous_oneClosedRow : Continuous oneClosedRow :=
  (continuous_pi fun _ => continuous_const.max continuous_id).subtype_mk _

private theorem oneClosedRow_eval (x : ClosedChamber 1) : oneClosedRow (x.val 0) = x := by
  apply Subtype.ext
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact max_eq_right (x.property.1 0)

@[simp] theorem crossBlockVandermonde_one (x : Row 1) : crossBlockVandermonde x = 1 := by
  simp [crossBlockVandermonde]

theorem centralSpectralDensity_one (ν : ℝ) (t : Time) (x y : Row 1) :
    centralSpectralDensity ν t x y = besqDensity ν t (x 0) (y 0) := by
  rw [centralSpectralDensity_of_strictMono ν t
    (show StrictMono x from fun i j hij => (hij.ne (Subsingleton.elim i j)).elim)]
  rw [crossBlockVandermonde_one, crossBlockVandermonde_one, one_mul, div_one, Matrix.det_fin_one]
  rfl

theorem doubleAlternant_one (f : ℝ → ℝ → ℝ) (u x : Row 1) :
    doubleAlternant f u x = f (u 0) (x 0) := by
  have hs (y : Row 1) : StrictMono y := fun i j hij => (hij.ne (Subsingleton.elim i j)).elim
  rw [doubleAlternant_of_strictMono _ (hs u) (hs x),
    crossBlockVandermonde_one, crossBlockVandermonde_one, one_mul, div_one, Matrix.det_fin_one]
  rfl

theorem centralSpectralSemigroup_one_hasDensityOn {k : ℕ} (hkn : 1 ≤ k)
    (t : Time) (ht : 0 < t) (x : ClosedChamber 1) :
    HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
      volume (positiveChamber 1) (centralSpectralDensity ((k - 1 : ℕ) : ℝ) t x.val) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he (y : Row 1) : e y = y 0 := by
    change y default = y 0
    rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _]
  have hvol : (volume : Measure (Row 1)).map e = volume :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).map_eq
  have hC : positiveChamber 1 = e ⁻¹' Ioi (0 : ℝ) := by
    ext y
    change (∀ i, 0 < y i) ∧ StrictMono y ↔ 0 < e y
    rw [he]
    exact ⟨fun h => h.1 0, fun h =>
      ⟨fun i => (show i = 0 from Subsingleton.elim _ _) ▸ h,
        fun i j hij => (hij.ne (Subsingleton.elim i j)).elim⟩⟩
  have hrestrict : ((volume : Measure (Row 1)).restrict (positiveChamber 1)).map e =
      volume.restrict (Ioi (0 : ℝ)) := by
    rw [hC, ← hvol]
    ext s hs
    rw [Measure.map_apply e.measurable hs,
      Measure.restrict_apply (e.measurable hs), Measure.restrict_apply hs,
      Measure.map_apply e.measurable (hs.inter measurableSet_Ioi), preimage_inter]
  let ν : ℝ := (k - 1 : ℕ)
  have hν : 0 ≤ ν := by positivity
  have h := hasDensityOn_besqTransition hν (x.property.1 0) t ht
  have hf : centralSpectralDensity ν t x.val = fun y => besqDensity ν t (x.val 0) (e y) := by
    funext y
    rw [centralSpectralDensity_one, he]
  change HasDensityOn _ volume (positiveChamber 1) (centralSpectralDensity ν t x.val)
  rw [hf]
  have hmeas : Measurable (besqDensity ν t (x.val 0)) :=
    (continuous_besqDensity hν t (x.val 0)).measurable
  refine ⟨(hmeas.comp e.measurable).aemeasurable, ?_, ?_⟩
  · rw [hC]
    filter_upwards [ae_restrict_mem (e.measurable measurableSet_Ioi)] with y hy
    exact (besqDensity_pos hν (x.property.1 0) hy t ht).le
  · apply e.measurableEmbedding.map_injective
    rw [Measure.map_map e.measurable measurable_subtype_coe, densityOn,
      map_withDensity_comp _ e e.measurable _ hmeas.ennreal_ofReal, hrestrict]
    have hp : e ∘ (Subtype.val : ClosedChamber 1 → Row 1) = fun y => y.val 0 :=
      funext fun y => he y.val
    rw [hp, centralSpectralSemigroup_one_map_eval hkn t ht x]
    exact h.2.2

private theorem besqDensity_one_zero_reweight {ν d : ℝ} (hν : 0 ≤ ν) (r : ℝ) :
    besqDensity ν 1 d r = besqDensity ν 1 0 r *
      (Real.exp (-d / 2) * (besselSeries ν (d * r) / besselSeries ν 0)) := by
  have h0 : besselSeries ν 0 ≠ 0 := (besselSeries_pos hν le_rfl).ne'
  simp only [besqDensity, NNReal.coe_one, div_one, mul_one, one_pow, zero_add, zero_mul]
  rw [show -(d + r) / 2 = -r / 2 + -d / 2 by ring, Real.exp_add]
  field_simp [h0]

private theorem ascendingEigenvalues_gram_one_eval {k : ℕ} (A : CMatrix k 1) :
    (ascendingEigenvalues (gram A)).val 0 = driftEnergy A := by
  rw [driftEnergy_eq_sum_ascendingEigenvalues, Fin.sum_univ_one]

private theorem density_eq_ae_of_measure_eq {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : densityOn volume (Ioi 0) f = densityOn volume (Ioi 0) g)
    (hf0 : ∀ r > 0, 0 ≤ f r) (hg0 : ∀ r > 0, 0 ≤ g r) :
    f =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] g := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hh : (μ.withDensity (fun r => ENNReal.ofReal (f r))).rnDeriv μ =
      (μ.withDensity (fun r => ENNReal.ofReal (g r))).rnDeriv μ :=
    congrArg (fun η : Measure ℝ => η.rnDeriv μ) h
  have hfg := (Measure.rnDeriv_withDensity μ hf.ennreal_ofReal).symm.trans
    (hh ▸ Measure.rnDeriv_withDensity μ hg.ennreal_ofReal)
  filter_upwards [hfg, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr hpos
  exact (ENNReal.ofReal_eq_ofReal_iff (hf0 r hpos) (hg0 r hpos)).mp hr

/-- In one column the terminal Gaussian norm already determines the entire
orbital weight. The argument compares the two time-one BESQ densities and
uses continuity to include the zero state. -/
theorem IsComplexMatrixBrownian.spectralOrbitWeight_one {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {P : Measure Ω} {B : Time → Ω → CMatrix k 1}
    (h : IsComplexMatrixBrownian P B) (hkn : 1 ≤ k) (M : CMatrix k 1) (x : ClosedChamber 1) :
    spectralOrbitWeight hkn M x =
      besselSeries ((k - 1 : ℕ) : ℝ) (driftEnergy M * x.val 0) /
        besselSeries ((k - 1 : ℕ) : ℝ) 0 := by
  let ν : ℝ := (k - 1 : ℕ)
  let d := driftEnergy M
  have hν : 0 ≤ ν := by positivity
  have hd : 0 ≤ d := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  let X : Ω → Set.Iic (1 : Time) → ClosedChamber 1 := fun ω s =>
    ascendingEigenvalues (gram (B s ω))
  let Y : Ω → Set.Iic (1 : Time) → ClosedChamber 1 := fun ω s =>
    ascendingEigenvalues (driftedGram B M s ω)
  let τ : Set.Iic (1 : Time) := ⟨1, le_rfl⟩
  let e : (Set.Iic (1 : Time) → ClosedChamber 1) → ℝ := fun w => (w τ).val 0
  let g (r : ℝ) := Real.exp (-d / 2) * spectralOrbitWeight hkn M (oneClosedRow r)
  have hg : Continuous g := continuous_const.mul ((continuous_spectralOrbitWeight hkn M).comp
    continuous_oneClosedRow)
  have hg0 r : 0 ≤ g r := mul_nonneg (Real.exp_nonneg _) (spectralOrbitWeight_pos hkn M _).le
  have he : Measurable e := (measurable_pi_apply 0).comp
    (measurable_subtype_coe.comp (measurable_pi_apply τ))
  have hX : Measurable X := Measurable.of_eval fun s =>
    (measurable_ascendingEigenvalues 1).comp (measurable_gram.comp (h.2.1 s))
  have hY : Measurable Y := Measurable.of_eval fun s =>
    (measurable_ascendingEigenvalues 1).comp (measurable_gram.comp ((h.2.1 s).add_const _))
  have ht : (0 : Time) < 1 := zero_lt_one
  have hXd : (P.map X).map e = besqTransition ν 1 0 := by
    rw [Measure.map_map he hX]
    have henergy : e ∘ X = fun ω => driftEnergy (B 1 ω) := by
      funext ω
      exact ascendingEigenvalues_gram_one_eval _
    rw [henergy]
    change P.map (driftEnergy ∘ B 1) = _
    rw [← Measure.map_map (continuous_driftEnergy k 1).measurable (h.2.1 1),
      (h.hasLaw_eval 1).map_eq]
    have hzero : driftEnergy (0 : CMatrix k 1) = 0 := by simp [driftEnergy]
    simpa only [zero_add, hzero] using matrixGaussian_map_driftEnergy_add hkn 1 ht (0 : CMatrix k 1)
  have hYd : (P.map Y).map e = besqTransition ν 1 d := by
    rw [Measure.map_map he hY]
    have henergy : e ∘ Y = fun ω => driftEnergy (M + B 1 ω) := by
      funext ω
      change (ascendingEigenvalues (driftedGram B M 1 ω)).val 0 = _
      rw [driftedGram, ascendingEigenvalues_gram_one_eval, NNReal.coe_one, one_smul, add_comm]
    rw [henergy]
    let F : CMatrix k 1 → ℝ := fun Z => driftEnergy (M + Z)
    have hF : Measurable F := ((continuous_driftEnergy k 1).comp
      (continuous_const.add continuous_id)).measurable
    change P.map (F ∘ B 1) = _
    rw [← Measure.map_map hF (h.2.1 1), (h.hasLaw_eval 1).map_eq]
    exact matrixGaussian_map_driftEnergy_add hkn 1 ht M
  have htilt : besqTransition ν 1 d = (besqTransition ν 1 0).withDensity
      (fun r => ENNReal.ofReal (g r)) := by
    have hpath : P.map Y = (P.map X).withDensity (fun w => ENNReal.ofReal (g (e w))) := by
      simpa only [X, Y, e, τ, g, d, oneClosedRow_eval, NNReal.coe_one, mul_one]
        using h.map_spectralPath_drift hkn M 1
    rw [← hYd, hpath, map_withDensity_comp _ e he _ hg.measurable.ennreal_ofReal, hXd]
  let f₀ := besqDensity ν 1 0
  let f₁ := besqDensity ν 1 d
  have hcf₀ : Continuous f₀ := continuous_besqDensity hν 1 0
  have hcf₁ : Continuous f₁ := continuous_besqDensity hν 1 d
  have hfg_density : densityOn volume (Ioi 0) (fun r => f₀ r * g r) =
      densityOn volume (Ioi 0) f₁ := by
    rw [← (hasDensityOn_besqTransition hν hd 1 ht).2.2, htilt]
    exact ((hasDensityOn_besqTransition hν le_rfl 1 ht).withDensity_mul hg.measurable hg0).2.2.symm
  have hfg := density_eq_ae_of_measure_eq (hcf₀.mul hg).measurable hcf₁.measurable hfg_density
    (fun r hr => mul_nonneg (besqDensity_pos hν le_rfl hr 1 ht).le (hg0 r))
    (fun r hr => (besqDensity_pos hν hd hr 1 ht).le)
  have hfg_pos := Measure.eqOn_open_of_ae_eq hfg isOpen_Ioi (hcf₀.mul hg).continuousOn hcf₁.continuousOn
  have hW : EqOn (fun r => spectralOrbitWeight hkn M (oneClosedRow r))
      (fun r => besselSeries ν (d * r) / besselSeries ν 0) (Ioi 0) := by
    intro r hr
    have heq := hfg_pos hr
    change f₀ r * (Real.exp (-d/2) * spectralOrbitWeight hkn M (oneClosedRow r)) = f₁ r at heq
    rw [show f₁ r = f₀ r * (Real.exp (-d/2) * (besselSeries ν (d*r) / besselSeries ν 0))
      from besqDensity_one_zero_reweight hν r, ← mul_assoc, ← mul_assoc] at heq
    exact mul_left_cancel₀ (mul_pos (besqDensity_pos hν le_rfl hr 1 ht) (Real.exp_pos _)).ne' heq
  have hClosed : IsClosed {r | spectralOrbitWeight hkn M (oneClosedRow r) =
      besselSeries ν (d * r) / besselSeries ν 0} := by
    apply isClosed_eq ((continuous_spectralOrbitWeight hkn M).comp continuous_oneClosedRow)
    exact (((contDiff_besselSeries hν).continuous.comp (continuous_const.mul continuous_id)).div_const _)
  have hx := hClosed.closure_subset_iff.mpr (show Ioi (0 : ℝ) ⊆ _ from fun _ hr => hW hr)
  rw [closure_Ioi] at hx
  have hr := hx (x.property.1 0 : x.val 0 ∈ Ici 0)
  change spectralOrbitWeight hkn M (oneClosedRow (x.val 0)) = _ at hr
  simpa only [oneClosedRow_eval] using hr

/-- Equation (3) for one column, at every nonnegative starting value and at
every positive time. The closed-state orbital transform is the actual kernel. -/
theorem IsComplexMatrixBrownian.driftedSpectrum_one_hasDensityOn
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {P : Measure Ω} {B : Time → Ω → CMatrix k 1}
    (h : IsComplexMatrixBrownian P B) (hkn : 1 ≤ k) (M : CMatrix k 1)
    (t : Time) (ht : 0 < t) (x : ClosedChamber 1) :
    HasDensityOn (Measure.map Subtype.val ((driftSpectralOrbitSemigroup hkn M).kernel t x))
      volume (positiveChamber 1)
      (driftSpectralDensity ((k - 1 : ℕ) : ℝ) (ascendingEigenvalues (gram M)).val t x.val) := by
  let ν : ℝ := (k - 1 : ℕ)
  have h0 : 0 < besselSeries ν 0 := besselSeries_pos (by positivity) le_rfl
  refine driftSpectralOrbitSemigroup_hasDensityOn_of_evaluations hkn M t x
    (centralSpectralSemigroup_one_hasDensityOn hkn t ht x) h0 ?_
  intro y
  rw [doubleAlternant_one, ascendingEigenvalues_gram_one_eval,
    h.spectralOrbitWeight_one hkn M y, ← mul_div_assoc, mul_div_cancel_left₀ _ h0.ne']



theorem theorem11_one_of_positive_times {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (hinterior : ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k 1) (M : CMatrix k 1),
      IsComplexMatrixBrownian P B →
      ∀ᵐ ω ∂P, ∀ t : Time, 0 < t → 0 < (ascendingEigenvalues (driftedGram B M t ω)).val 0) :
    theorem11Statement k 1 (Ω := Ω) := by
  intro hkn P B M h
  refine ⟨driftSpectralOrbitSemigroup hkn M, h.hasMarkovLaw_driftedSpectrum hkn M,
    h.driftedSpectrum_zero_ae M, ?_, h.driftedSpectrum_one_hasDensityOn hkn M⟩
  filter_upwards [hinterior P B M h] with ω hω
  intro t ht
  exact ⟨fun i => (show i = 0 from Subsingleton.elim _ _) ▸ hω t ht,
    fun i j hij => (hij.ne (Subsingleton.elim i j)).elim⟩

end MatrixBMDrift
