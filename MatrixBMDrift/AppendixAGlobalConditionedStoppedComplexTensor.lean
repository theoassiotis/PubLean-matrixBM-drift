module

public import MatrixBMDrift.AppendixAGlobalConditionedComplexTensor
public import MatrixBMDrift.AppendixAGlobalConditionedLocalSmoothTensor

/-! # Actual compact-stopped complex tensor martingales

The finite real/imaginary expansion assembles the checked real local-smooth
tensor martingales on the actual eternally conditioned law. Compact-prefix
regularity supplies every real generator time integral used in the algebra.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace MatrixBMDrift

/-- The literal complex tensor generator compensator at the genuine joint
compact exit, with the deterministic initial state kept exactly. -/
def appendixStoppedComplexTensorCompensator {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (f : Fin n → ℝ → ℂ) (K : Set (Row n)) (T : Time)
    (t : Time) (w : EnsemblePath n) : ℂ :=
  appendixComplexTensorPathCompensator D rate x f (fun s => observe s w)
    (min t (appendixCompactExit K observe T w))

/-- The explicit same-filtration version is the finite complex-linear
combination of the existing canonical real tensor martingales. -/
def appendixCanonicalStoppedComplexTensorCompensator {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (f : Fin n → ℝ → ℂ) (K : Set (Row n)) (T : Time)
    (t : Time) (w : EnsemblePath n) : ℂ :=
  ∑ σ : Fin n → Bool, appendixComplexTensorCoefficient σ *
    (appendixCanonicalStoppedTensorCompensator D rate x
      (appendixComplexTensorRealTest f σ) K T t w : ℂ)

/-- Every globally real-smooth complex scalar tensor has a genuine stopped
martingale version under the actual conditioned law. Its trajectories are
continuous everywhere, and one conull event identifies it with the literal
complex generator compensator simultaneously at all times. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_complex_tensor_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i)) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
      (noCollision D.interval)
    Martingale (appendixCanonicalStoppedComplexTensorCompensator D rate x f K T)
      (appendixObservationFiltration n) Q ∧
      (∀ w, Continuous (fun t => appendixCanonicalStoppedComplexTensorCompensator D rate x f K T t w)) ∧
      (∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedComplexTensorCompensator D rate x f K T t w =
        appendixStoppedComplexTensorCompensator D rate x f K T t w) := by
  dsimp only
  classical
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
    (noCollision D.interval)
  let q := appendixCompactExit K observe T
  let F := appendixComplexTensorRealTest f
  have hF (σ : Fin n → Bool) (i : Fin n) : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (F σ i) :=
    appendixComplexTensorRealTest_smooth f hf σ i
  have hreal (σ : Fin n → Bool) :=
    hD.appendixConditioned_stopped_localSmooth_tensor_martingale hAO rate horder hr x l u hlu hseg
      K hK hxK hKbox hKreg hKch (F σ) (fun i => (hF σ i).contDiffOn) T
  have hm : Martingale (appendixCanonicalStoppedComplexTensorCompensator D rate x f K T)
      (appendixObservationFiltration n) Q :=
    appendixComplexLinearCombination_martingale (appendixObservationFiltration n)
      appendixComplexTensorCoefficient
      (fun σ => appendixCanonicalStoppedTensorCompensator D rate x (F σ) K T)
      (fun σ => (hreal σ).1)
  have hc (w : EnsemblePath n) :
      Continuous (fun t => appendixCanonicalStoppedComplexTensorCompensator D rate x f K T t w) := by
    apply continuous_finsetSum
    intro σ _
    exact continuous_const.mul (Complex.continuous_ofReal.comp ((hreal σ).2.1 w))
  refine ⟨hm,hc,?_⟩
  have hstart : ∀ᵐ w ∂Q, observe 0 w = x :=
    (independentLaw_ae_start hD hr (hKch hxK).1).filter_mono
      ProbabilityTheory.cond_absolutelyContinuous.ae_le
  have hversions : ∀ᵐ w ∂Q, ∀ σ : Fin n → Bool, ∀ t,
      appendixCanonicalStoppedTensorCompensator D rate x (F σ) K T t w =
        appendixStoppedSingularTensorCompensator D rate x (F σ) K T t w :=
    ae_all_iff.mpr fun σ => (hreal σ).2.2
  filter_upwards [hstart,hversions] with w hw hv t
  have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
    (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
  have hi (σ : Fin n → Bool) : IntervalIntegrable
      (fun r : ℝ => appendixSingularTensorGenerator D rate (F σ) (observe r.toNNReal w))
      volume 0 ((min t (q w) : Time) : ℝ) := by
    have hpath : Continuous (fun r : ℝ => observe r.toNNReal w) :=
      continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal)
    have hmap : MapsTo (fun r : ℝ => observe r.toNNReal w)
        (uIcc (0:ℝ) ((min t (q w) : Time) : ℝ)) (appendixRegularDomain D rate) := by
      intro r hrr
      rw [uIcc_of_le (min t (q w)).coe_nonneg] at hrr
      have hrt : r.toNNReal ≤ min t (q w) := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
      exact hKreg (hstay _ (hrt.trans (min_le_right t (q w))))
    exact ((hD.appendixSingularTensorGenerator_continuousOn rate hr (F σ) (hF σ)).comp
      hpath.continuousOn hmap).intervalIntegrable
  have he := appendixComplexTensorPathCompensator_expansion D rate x f hf
    (fun s => observe s w) (min t (q w)) hi
  change (∑ σ : Fin n → Bool, appendixComplexTensorCoefficient σ *
    (appendixCanonicalStoppedTensorCompensator D rate x (F σ) K T t w : ℂ)) = _
  unfold appendixStoppedComplexTensorCompensator
  rw [he]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hv σ t]
  rfl

/-- Existence interface with the complete literal stopped tensor and generator
formula exposed. No generator integrability or complex martingale premise is
supplied: both come from the actual compact-stopped real tensor construction. -/
theorem DiffusionFamily.IsAdmissible.exists_appendixConditioned_stopped_complex_tensor_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i)) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
      (noCollision D.interval)
    let q := appendixCompactExit K observe T
    ∃ M : Time → EnsemblePath n → ℂ,
      Martingale M (appendixObservationFiltration n) Q ∧
      (∀ w, Continuous (fun t => M t w)) ∧
      (∀ᵐ w ∂Q, ∀ t, M t w =
        (∏ i, f i (observe (min t (q w)) w i)) - (∏ i, f i (x i)) -
          ∫ r in (0:ℝ)..((min t (q w) : Time) : ℝ),
            appendixComplexSingularTensorGenerator D rate f (observe r.toNNReal w)) := by
  refine ⟨appendixCanonicalStoppedComplexTensorCompensator D rate x f K T, ?_⟩
  simpa only [appendixStoppedComplexTensorCompensator, appendixComplexTensorPathCompensator] using
    hD.appendixConditioned_stopped_complex_tensor_martingale hAO rate horder hr x l u hlu hseg
      K hK hxK hKbox hKreg hKch f hf T

end MatrixBMDrift
