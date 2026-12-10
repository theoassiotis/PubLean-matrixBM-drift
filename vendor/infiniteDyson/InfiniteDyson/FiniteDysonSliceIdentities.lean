module

public import InfiniteDyson.FiniteMarkedGridFubini
public import InfiniteDyson.FiniteMarkedDysonPairing
public import InfiniteDyson.FiniteDysonFullGridDensity
public import InfiniteDyson.FiniteGaussianFactorialSlice

/-! Determinantal factorial densities on each vector of observation times.
The mixed reference measures add physical Dirac marks only at their own levels. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Classical

namespace InfiniteDyson

variable {ι : Type*} [Fintype ι] {m n : ℕ}

/-- The actual full Gaussian row density in flattened labelled coordinates. -/
def finiteDysonFlatGridDensity (a : Fin n → ℝ) (v : Fin m → Time)
    (y : (Fin m × Fin n) → ℝ) : ℝ :=
  finiteGaussianFullGridDensity a v (Function.curry y)

private theorem measurePreserving_grid_curry (m n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin n) ℝ)
      (volume : Measure ((Fin m × Fin n) → ℝ)) (volume : Measure (Fin m → Fin n → ℝ)) :=
  measurePreserving_finite_array_curry (fun _ : Fin m × Fin n => (volume : Measure ℝ))

theorem integrable_finiteDysonFlatGridDensity (a : Fin n → ℝ) (v : Fin m → Time)
    (hv : ∀ k, v k ≠ 0) : Integrable (finiteDysonFlatGridDensity a v) :=
  (measurePreserving_grid_curry m n).integrable_comp_of_integrable
    (integrable_finiteGaussianFullGridDensity a v hv)

private theorem observationMarkedDet_eq_ofReal_fibre {a : Fin n → ℝ}
    (t : Fin m → Time) (level : ι → Fin m) (z : ι → ℝ)
    (hint : Integrable (finiteDysonFlatGridDensity a (finiteGridElapsed t))
      (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) Finset.univ))
    (hchain : ∀ S : Finset ι,
      (↑(∫ y, finiteDysonFlatGridDensity a (finiteGridElapsed t) y
        ∂markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) : ℂ) =
      (1 + Matrix.diagonal (markedDysonIndicator S) * markedDysonTransposeKernel a (t ∘ level) z).det) :
    (markedDysonTransposeKernel a (t ∘ level) z).det =
      (gridMarkedFibreSum level (finiteDysonFlatGridDensity a (finiteGridElapsed t)) z : ℂ) := by
  let H := finiteDysonFlatGridDensity a (finiteGridElapsed t)
  let w (S : Finset ι) := (-1 : ℝ) ^ (Fintype.card ι-S.card)
  have hcollision (y : Fin m × Fin n → ℝ) (k : Fin m) (i j : Fin n)
      (hij : i ≠ j) (he : y (k,i) = y (k,j)) : H y = 0 :=
    finiteGaussianFullGridDensity_eq_zero_of_row_collision a _ (Function.curry y) k i j hij he
  have hAlt := alternating_markedDyson_integral_eq_fibre level z H hcollision hint
  have hAltC := congrArg Complex.ofReal hAlt
  have hdet := sum_alternating_markedDyson_det a (t ∘ level) z
  calc
    _ = ∑ S ∈ (Finset.univ : Finset ι).powerset, w S •
        (1 + Matrix.diagonal (markedDysonIndicator S) * markedDysonTransposeKernel a (t ∘ level) z).det :=
      hdet.symm
    _ = (↑(∑ S ∈ (Finset.univ : Finset ι).powerset,
        w S • ∫ y, H y ∂markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) : ℂ) := by
      simp_rw [← hchain, Complex.ofReal_sum, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
      rfl
    _ = _ := hAltC

private theorem observationKernelDet_eq_transpose {a : Fin n → ℝ} (t : Fin m → Time)
    (level : ι → Fin m) (z : ι → ℝ) :
    (Matrix.of fun i j : ι => finiteGaussianHeatDualKernel a (t (level i)) (z i)
      (t (level j)) (z j)).det = (markedDysonTransposeKernel a (t ∘ level) z).det := by
  have h : (Matrix.of fun i j : ι => finiteGaussianHeatDualKernel a (t (level i)) (z i)
      (t (level j)) (z j)) = (markedDysonTransposeKernel a (t ∘ level) z).transpose := by
    ext i j
    exact (markedDysonTransposeKernel_transpose_apply a (t ∘ level) z i j).symm
  rw [h, Matrix.det_transpose]

/-- The checked marked integral identity gives the real, nonnegative and
integrable factorial density, together with all bounded Borel slice tests. -/
theorem finiteGaussianFactorialSlice_of_marked_integral {a : Fin n → ℝ}
    (ha : StrictMono a) (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0<t k)
    (level : ι → Fin m)
    (hint : ∀ z : ι → ℝ, Integrable (finiteDysonFlatGridDensity a (finiteGridElapsed t))
      (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) Finset.univ))
    (hchain : ∀ (z : ι → ℝ) (S : Finset ι),
      (↑(∫ y, finiteDysonFlatGridDensity a (finiteGridElapsed t) y
        ∂markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) : ℂ) =
      (1 + Matrix.diagonal (markedDysonIndicator S) * markedDysonTransposeKernel a (t ∘ level) z).det) :
    let D (z : ι → ℝ) := (Matrix.of fun i j : ι => finiteGaussianHeatDualKernel a (t (level i)) (z i)
      (t (level j)) (z j)).det
    (∀ z, (D z).im = 0 ∧ 0 ≤ (D z).re) ∧ Integrable (fun z => (D z).re) ∧
      ∀ (g : (ι → ℝ) → ℝ), Measurable g → (∃ C, ∀ z, ‖g z‖ ≤ C) →
        (∫ z, g z * (D z).re) =
          ∫ y, finiteGaussianFullGridDensity a (finiteGridElapsed t) y *
            ∑ e : ι ↪ Fin m × Fin n, if gridMarkCompatible level e then g (fun i => y (e i).1 (e i).2) else 0 := by
  let D (z : ι → ℝ) := (Matrix.of fun i j : ι => finiteGaussianHeatDualKernel a (t (level i)) (z i)
    (t (level j)) (z j)).det
  let H := finiteDysonFlatGridDensity a (finiteGridElapsed t)
  have hH : Integrable H := integrable_finiteDysonFlatGridDensity a _ (finiteGridElapsed_ne_zero ht hpos)
  have he (z : ι → ℝ) : D z = (gridMarkedFibreSum level H z : ℂ) :=
    (observationKernelDet_eq_transpose t level z).trans
      (observationMarkedDet_eq_ofReal_fibre t level z (hint z) (hchain z))
  refine ⟨fun z => ?_, ?_, ?_⟩
  · change (D z).im = 0 ∧ 0 ≤ (D z).re
    rw [he z, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, gridMarkedFibreSum_nonneg level H (fun y =>
      finiteGaussianFullGridDensity_nonneg (⟨a,ha⟩ : StrictY n) _ (Function.curry y)) z⟩
  · change Integrable (fun z => (D z).re)
    simp_rw [he, Complex.ofReal_re]
    simpa only [one_smul] using integrable_gridMarkedFibreSum_mul level H hH
      (fun _ => 1) measurable_const 1 (by intro z; norm_num)
  · rintro g hg ⟨C,hC⟩
    have hf := integral_gridMarkedFibreSum_mul level H hH g hg C hC
    change (∫ z, g z * (D z).re) = _
    simp_rw [he, Complex.ofReal_re]
    rw [show (∫ z, g z * gridMarkedFibreSum level H z) =
        ∫ z, g z • gridMarkedFibreSum level H z from rfl, hf]
    have hh := (measurePreserving_grid_curry m n).integral_comp
      (MeasurableEquiv.curry (Fin m) (Fin n) ℝ).measurableEmbedding
      (fun y : Fin m → Fin n → ℝ => finiteGaussianFullGridDensity a (finiteGridElapsed t) y *
        ∑ e : ι ↪ Fin m × Fin n, if gridMarkCompatible level e then g (fun i => y (e i).1 (e i).2) else 0)
    convert hh using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => mul_comm _ _

private theorem ofReal_finiteDysonFlatGridDensity {a : Fin n → ℝ}
    (t : Fin m → Time) (y : Fin m × Fin n → ℝ) :
    (finiteDysonFlatGridDensity a (finiteGridElapsed t) y : ℂ) =
      finiteMarkedDysonArrayIntegrand a t y / (n.factorial : ℂ)^m := by
  simp only [finiteDysonFlatGridDensity, finiteGaussianFullGridDensity, finiteMarkedDysonArrayIntegrand,
    div_div, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  rfl

/-- The continuous actual marked row integral evaluates to the extended
finite determinant for exactly the selected space-time marks. -/
theorem integral_finiteDysonFlatGridDensity_marked {a : Fin n → ℝ}
    (ha : Injective a) (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0<t k)
    (level : ι → Fin m) (z : ι → ℝ) (S : Finset ι) :
    (↑(∫ y, finiteDysonFlatGridDensity a (finiteGridElapsed t) y
      ∂markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) : ℂ) =
    (1 + Matrix.diagonal (markedDysonIndicator S) * markedDysonTransposeKernel a (t ∘ level) z).det := by
  let τ := t ∘ level
  let L := observationMarkedChain S τ z m t 0
  let T := observationChainTerminal m t 0
  let q (i : Fin n) := gaussianDualValue a i T
  let μ : Measure ((Fin m × Fin n) → ℝ) :=
    markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S
  let e := markedDysonFlatArrayEquiv (n:=n) S level z t 0
  let G (y : Fin L.length → Fin n → ℝ) :=
    finiteAndreiefChainIntegrand L q a ((finiteRowChainEquiv n L.length).symm y)
  have hL := observationMarkedChain_isGaussianMarked S τ z t ht hpos
  have hI : AndreiefChainIntegrable q L := gaussianMarkedChain_integrable
    (fun i => gaussianDualPolynomial a i T) L hL
  have hAnd := integral_finiteAndreiefChain_array_normalized L q hI a
  have hlen : L.length = m := observationMarkedChain_length S τ z t 0
  have hpres : MeasurePreserving e μ (finiteRowArrayMeasure n L) :=
    measurePreserving_markedDysonFlatArrayEquiv S level z t ht.injective 0
  have hGrid (y : Fin m × Fin n → ℝ) : G (e y) = finiteMarkedDysonArrayIntegrand a t y :=
    finiteAndreief_markedDysonArray_eq_integrand a ha S level z t y
  have hraw : (∫ y, finiteMarkedDysonArrayIntegrand a t y ∂μ) = ∫ y, G y ∂finiteRowArrayMeasure n L := by
    calc
      _ = ∫ y, G (e y) ∂μ := integral_congr_ae (Eventually.of_forall fun y => (hGrid y).symm)
      _ = _ := hpres.integral_comp e.measurableEmbedding G
  calc
    _ = ∫ y, (finiteDysonFlatGridDensity a (finiteGridElapsed t) y : ℂ) ∂μ :=
      integral_complex_ofReal.symm
    _ = (∫ y, G y ∂finiteRowArrayMeasure n L) / (n.factorial : ℂ)^m := by
      simp_rw [ofReal_finiteDysonFlatGridDensity]
      rw [integral_div, hraw]
    _ = (Matrix.of fun i j => scalarAndreiefChain L (q i) (a j)).det := by
      change (∫ y, G y ∂finiteRowArrayMeasure n L) / (n.factorial : ℂ)^L.length = _ at hAnd
      rw [congrArg (fun d : ℕ => (n.factorial : ℂ)^d) hlen] at hAnd
      exact hAnd
    _ = _ := by
      rw [← Matrix.det_transpose]
      exact observationMarkedChain_pairing_det ha t ht hpos level z S

theorem integrable_finiteDysonFlatGridDensity_marked {a : Fin n → ℝ}
    (ha : Injective a) (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0<t k)
    (level : ι → Fin m) (z : ι → ℝ) (S : Finset ι) :
    Integrable (finiteDysonFlatGridDensity a (finiteGridElapsed t))
      (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) := by
  have h := (integrable_finiteMarkedDysonArrayIntegrand a ha S level z t ht hpos).div_const
    ((n.factorial : ℂ)^m)
  have hC : Integrable (fun y => (finiteDysonFlatGridDensity a (finiteGridElapsed t) y : ℂ))
      (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) :=
    h.congr (Eventually.of_forall fun y => (ofReal_finiteDysonFlatGridDensity t y).symm)
  have hRe := hC.re
  change Integrable (fun y => Complex.re (finiteDysonFlatGridDensity a (finiteGridElapsed t) y : ℂ))
    (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) at hRe
  simpa only [Complex.ofReal_re] using hRe

/-- The finite Gaussian Dyson factorial identity for every observation-time
vector, with the actual bounded Borel test and local-mass conventions. -/
theorem finiteGaussianFactorialSliceInput : FiniteGaussianFactorialSliceInput := by
  intro n m a ha t ht hpos r level
  have hDec : instDecidableEqFin r =
      (fun i j : Fin r => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  have hDet (z : Fin r → ℝ) : finiteGaussianSliceDet a t level z =
      @Matrix.det (Fin r) (fun i j => Classical.propDecidable (i = j)) (Fin.fintype r)
        ℂ Complex.commRing (Matrix.of fun i j =>
          finiteGaussianHeatDualKernel a (t (level i)) (z i) (t (level j)) (z j)) := by
    exact congrArg (fun d => @Matrix.det (Fin r) d (Fin.fintype r) ℂ Complex.commRing
      (Matrix.of fun i j => finiteGaussianHeatDualKernel a (t (level i)) (z i) (t (level j)) (z j))) hDec
  simp_rw [hDet]
  have h := finiteGaussianFactorialSlice_of_marked_integral ha t ht hpos level
    (fun z => integrable_finiteDysonFlatGridDensity_marked ha.injective t ht hpos level z Finset.univ)
    (fun z S => integral_finiteDysonFlatGridDensity_marked ha.injective t ht hpos level z S)
  refine ⟨?_, ?_, ?_⟩
  · simpa only using h.1
  · simpa only using h.2.1
  · intro g hg hbound
    rw [h.2.2 g hg hbound]
    apply integral_congr_ae
    filter_upwards with y
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : ∀ i, (e i).1 = level i
    · rw [if_pos (show gridMarkCompatible level e from he), if_pos he]
    · rw [if_neg (show ¬gridMarkCompatible level e from he), if_neg he]

end InfiniteDyson
