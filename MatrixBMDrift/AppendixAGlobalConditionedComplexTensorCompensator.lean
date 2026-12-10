module

public import MatrixBMDrift.AppendixAGlobalConditionedComplexTensorGenerator
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Complex compensators as finite linear combinations of real martingales -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace MatrixBMDrift

/-- The complex tensor compensated by the literal singular generator along
an arbitrary real row path, with a specified deterministic initial state. -/
def appendixComplexTensorPathCompensator {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (f : Fin n → ℝ → ℂ) (p : Time → Row n) (t : Time) : ℂ :=
  (∏ i, f i (p t i)) - (∏ i, f i (x i)) -
    ∫ r in (0 : ℝ)..(t : ℝ), appendixComplexSingularTensorGenerator D rate f (p r.toNNReal)

/-- The finite generator expansion passes through the actual time integral
when each real generator term is interval integrable. -/
theorem appendixComplexTensorPathCompensator_expansion {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (f : Fin n → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i))
    (p : Time → Row n) (t : Time)
    (hi : ∀ σ : Fin n → Bool, IntervalIntegrable
      (fun r : ℝ => appendixSingularTensorGenerator D rate
        (appendixComplexTensorRealTest f σ) (p r.toNNReal)) volume 0 t) :
    appendixComplexTensorPathCompensator D rate x f p t =
      ∑ σ : Fin n → Bool, appendixComplexTensorCoefficient σ *
        ((appendixTensorTest (appendixComplexTensorRealTest f σ) (p t) -
          appendixTensorTest (appendixComplexTensorRealTest f σ) x -
          ∫ r in (0 : ℝ)..(t : ℝ), appendixSingularTensorGenerator D rate
            (appendixComplexTensorRealTest f σ) (p r.toNNReal) : ℝ) : ℂ) := by
  classical
  have hic (σ : Fin n → Bool) : IntervalIntegrable
      (fun r : ℝ => appendixComplexTensorCoefficient σ *
        (appendixSingularTensorGenerator D rate (appendixComplexTensorRealTest f σ)
          (p r.toNNReal) : ℂ)) volume 0 t := by
    apply IntervalIntegrable.const_mul
    exact intervalIntegrable_iff.mpr (Complex.ofRealCLM.integrable_comp (hi σ).def')
  have hInt : (∫ r in (0 : ℝ)..(t : ℝ),
      appendixComplexSingularTensorGenerator D rate f (p r.toNNReal)) =
      ∑ σ : Fin n → Bool, appendixComplexTensorCoefficient σ *
        ((∫ r in (0 : ℝ)..(t : ℝ), appendixSingularTensorGenerator D rate
          (appendixComplexTensorRealTest f σ) (p r.toNNReal) : ℝ) : ℂ) := by
    simp_rw [appendixComplexSingularTensorGenerator_expansion D rate f hf]
    rw [intervalIntegral.integral_finsetSum (fun σ _ => hic σ)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  unfold appendixComplexTensorPathCompensator
  rw [appendixComplexTensorTest_expansion, appendixComplexTensorTest_expansion, hInt]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  push_cast
  ring

/-- A continuous real-linear image preserves a true martingale, by commuting
the linear map with the actual conditional expectation. -/
theorem appendix_real_martingale_clm
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} (ℱ : Filtration Time mΩ) (M : Time → Ω → E)
    (hM : Martingale M ℱ P) (L : E →L[ℝ] F) :
    Martingale (fun t ω => L (M t ω)) ℱ P := by
  refine ⟨fun t => L.cont.comp_stronglyMeasurable (hM.stronglyAdapted t), ?_⟩
  intro s t hst
  have hc := ContinuousLinearMap.comp_condExp_comm (m := ℱ s) (hM.integrable t) L
  filter_upwards [hc, hM.condExp_ae_eq hst] with ω hcω hmω
  exact hcω.symm.trans (congrArg L hmω)

/-- An arbitrary finite family of actual real martingales gives its actual
complex-linear combination as a martingale on the same filtration and measure. -/
theorem appendixComplexLinearCombination_martingale
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration Time mΩ) (c : κ → ℂ) (M : κ → Time → Ω → ℝ)
    (hM : ∀ i, Martingale (M i) ℱ P) :
    Martingale (fun t ω => ∑ i, c i * (M i t ω : ℂ)) ℱ P := by
  classical
  have hterm (i : κ) : Martingale (fun t ω => c i * (M i t ω : ℂ)) ℱ P :=
    appendix_real_martingale_clm ℱ (M i) (hM i)
      (((ContinuousLinearMap.mul ℝ ℂ) (c i)).comp Complex.ofRealCLM)
  have hsum (s : Finset κ) : Martingale (fun t ω => ∑ i ∈ s, c i * (M i t ω : ℂ)) ℱ P := by
    induction s using Finset.induction_on with
    | empty =>
      convert martingale_zero ℂ ℱ P using 1
      funext t ω
      simp
    | @insert i s hi ih =>
      convert (hterm i).add ih using 1
      funext t ω
      simp only [Finset.sum_insert hi, Pi.add_apply]
  exact hsum Finset.univ

end MatrixBMDrift
