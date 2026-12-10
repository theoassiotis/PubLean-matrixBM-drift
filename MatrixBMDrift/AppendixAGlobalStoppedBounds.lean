module
public import MatrixBMDrift.AppendixAGlobalStoppedUniqueness

/-! # Exact square-distance control for raw closed-exit vector comparisons -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

def appendixSquareDistance {n : ℕ} (x y : Row n) : ℝ := ∑ i, (x i-y i)^2

lemma appendixSquareDistance_nonneg {n : ℕ} (x y : Row n) :
    0 ≤ appendixSquareDistance x y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma norm_sq_le_appendixSquareDistance {n : ℕ} (x y : Row n) :
    ‖x-y‖^2 ≤ appendixSquareDistance x y := by
  let S := appendixSquareDistance x y
  have hS : 0 ≤ S := appendixSquareDistance_nonneg x y
  have hi (i : Fin n) : ‖x i-y i‖ ≤ Real.sqrt S := by
    apply (Real.le_sqrt (norm_nonneg _) hS).mpr
    rw [Real.norm_eq_abs, sq_abs]
    dsimp only [S,appendixSquareDistance]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j-y j)) (Finset.mem_univ i)
  have hp : ‖x-y‖ ≤ Real.sqrt S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr hi
  have hpSq := (sq_le_sq₀ (norm_nonneg (x-y)) (Real.sqrt_nonneg S)).mpr hp
  rw [Real.sq_sqrt hS] at hpSq
  exact hpSq

/-- The pointwise coupled generator estimate used by the stopped comparison. -/
lemma appendixSquare_generator_le {n : ℕ} (b σ : Row n → Row n) (Lb Lσ : ℝ≥0)
    (hb : ∀ i, LipschitzWith Lb (fun x => b x i))
    (hσ : ∀ i, LipschitzWith Lσ (fun x => σ x i)) (x y : Row n) :
    (∑ i, (2*(x i-y i)*(b x i-b y i)+(σ x i-σ y i)^2)) ≤
      (1+(n:ℝ)*((Lb:ℝ)^2+(Lσ:ℝ)^2))*appendixSquareDistance x y := by
  have hN := norm_sq_le_appendixSquareDistance x y
  have hterm (i : Fin n) :
      2*(x i-y i)*(b x i-b y i)+(σ x i-σ y i)^2 ≤
        (x i-y i)^2+((Lb:ℝ)^2+(Lσ:ℝ)^2)*appendixSquareDistance x y := by
    have hb' := (hb i).dist_le_mul x y
    have hs' := (hσ i).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hb' hs'
    have hbSq : (b x i-b y i)^2 ≤ (Lb:ℝ)^2*‖x-y‖^2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg Lb.property (norm_nonneg (x-y)))).mpr hb'
      rw [Real.norm_eq_abs, sq_abs, mul_pow] at h
      exact h
    have hsSq : (σ x i-σ y i)^2 ≤ (Lσ:ℝ)^2*‖x-y‖^2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg Lσ.property (norm_nonneg (x-y)))).mpr hs'
      rw [Real.norm_eq_abs, sq_abs, mul_pow] at h
      exact h
    nlinarith [sq_nonneg ((x i-y i)-(b x i-b y i)),
      mul_le_mul_of_nonneg_left hN (sq_nonneg (Lb:ℝ)),
      mul_le_mul_of_nonneg_left hN (sq_nonneg (Lσ:ℝ))]
  have hsum := Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin n))) => hterm i)
  convert hsum using 1 <;>
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, appendixSquareDistance] <;> ring

/-- Bounded stopped square distances have continuous expectations and the
exact time/expectation interchange required by Gronwall. -/
theorem appendixStoppedSquare_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ}
    (ℱ : Filtration Time mΩ) (f : Time → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω))
    (X Y : Time → Ω → Row n) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (T : Time) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, ∀ i,
      ‖X s ω i‖ ≤ (C:ℝ) ∧ ‖Y s ω i‖ ≤ (C:ℝ)) :
    let U := fun t ω => appendixSquareDistance
      (X (min t (boundedClosedExitTime f T ω)) ω) (Y (min t (boundedClosedExitTime f T ω)) ω)
    (∀ t, Integrable (U t) P) ∧ Continuous (fun t => ∫ ω, U t ω ∂P) ∧
      ∀ S : Time, Integrable (fun ω => ∫ r in Ioc (0:ℝ) (S:ℝ), U r.toNNReal ω) P ∧
        (∫ ω, (∫ r in Ioc (0:ℝ) (S:ℝ), U r.toNNReal ω) ∂P) =
          ∫ r in Ioc (0:ℝ) (S:ℝ), ∫ ω, U r.toNNReal ω ∂P := by
  dsimp only
  let Z := fun t ω => X (min t (boundedClosedExitTime f T ω)) ω
  let W := fun t ω => Y (min t (boundedClosedExitTime f T ω)) ω
  let U := fun t ω => appendixSquareDistance (Z t ω) (W t ω)
  have hZm (t) := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc n X hXa hXc T t
  have hWm (t) := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc n Y hYa hYc T t
  have hm (t) : AEStronglyMeasurable (U t) P :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ =>
      (((continuous_apply i).comp_aestronglyMeasurable (hZm t)).sub
        ((continuous_apply i).comp_aestronglyMeasurable (hWm t))).pow 2)
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact continuous_finsetSum _ (fun i _ =>
      ((((continuous_apply i).comp hx).sub ((continuous_apply i).comp hy)).comp
        (continuous_id.min continuous_const)).pow 2)
  let D : ℝ≥0 := ⟨(n:ℝ)*(2*(C:ℝ))^2, by positivity⟩
  have hbound : ∀ᵐ ω ∂P, ∀ t, ‖U t ω‖ ≤ (D:ℝ) := by
    filter_upwards [hb] with ω hω t
    have hterm (i : Fin n) : (Z t ω i-W t ω i)^2 ≤ (2*(C:ℝ))^2 := by
      have h := hω (min t (boundedClosedExitTime f T ω)) (min_le_right _ _) i
      have hn : ‖Z t ω i-W t ω i‖ ≤ 2*(C:ℝ) :=
        (norm_sub_le _ _).trans (by linarith only [h.1,h.2])
      have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) C.property)).mpr hn
      rw [Real.norm_eq_abs, sq_abs] at hs
      exact hs
    rw [Real.norm_eq_abs, abs_of_nonneg (appendixSquareDistance_nonneg _ _)]
    exact (Finset.sum_le_sum (fun i _ => hterm i)).trans_eq (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; rfl)
  exact ⟨fun t => (integrable_const (D:ℝ)).mono' (hm t) (hbound.mono (fun _ h => h t)),
    bounded_process_expectation_continuous U hm hc D hbound,
    fun S => bounded_process_time_expectation U hm hc D hbound S⟩

end MatrixBMDrift
