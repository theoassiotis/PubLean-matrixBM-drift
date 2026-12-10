module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! # Trace and two-leg multiplication with sources born at different levels -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- Finite correction with one summand for each source, including unborn ones. -/
def virtualKernelCorrection {τ X : Type*} {n : ℕ}
    (B F : τ → Fin n → X → ℝ) (s t : τ) (u v : X) : ℝ :=
  ∑ i, B s i u*F t i v

/-- The causal propagation is subtracted from the finite correction. -/
def virtualExtendedKernel {τ X : Type*} {n : ℕ}
    (B F : τ → Fin n → X → ℝ) (P : τ → τ → X → X → ℝ)
    (s t : τ) (u v : X) : ℝ := virtualKernelCorrection B F s t u v-P s t u v

/-- The correction restricted to sources already born at the integrated level. -/
def virtualActiveCorrection {τ X : Type*} [LinearOrder τ] {n : ℕ} (birth : Fin n → τ)
    (B F : τ → Fin n → X → ℝ) (a s t : τ) (u v : X) : ℝ :=
  ∑ i, if birth i ≤ a then B s i u*F t i v else 0

/-- Exact analytic inputs: active-source biorthogonality, the two propagation
laws, and causal Chapman--Kolmogorov. Every required product is integrable.
These fields are scalar input identities, not trace or kernel-product conclusions. -/
structure VirtualKernelProductLaws {τ X : Type*} [LinearOrder τ]
    [MeasurableSpace X] {n : ℕ} (μ : Measure X) (birth : Fin n → τ)
    (B F : τ → Fin n → X → ℝ) (P : τ → τ → X → X → ℝ) : Prop where
  forward_zero : ∀ t i, ¬ birth i ≤ t → ∀ v, F t i v = 0
  causal : ∀ s t, ¬ s < t → ∀ u v, P s t u v = 0
  pair : ∀ a i j, Integrable (fun z => F a i z*B a j z) μ ∧
    (∫ z, F a i z*B a j z ∂μ) = if i = j then (if birth i ≤ a then 1 else 0) else 0
  backward : ∀ s a, s < a → ∀ i u,
    Integrable (fun z => P s a u z*B a i z) μ ∧
      (∫ z, P s a u z*B a i z ∂μ) = B s i u
  forward : ∀ a t, a < t → ∀ i v,
    Integrable (fun z => F a i z*P a t z v) μ ∧
      (∫ z, F a i z*P a t z v ∂μ) = if birth i ≤ a then F t i v else 0
  chapman : ∀ s a t, s < a → a < t → ∀ u v,
    Integrable (fun z => P s a u z*P a t z v) μ ∧
      (∫ z, P s a u z*P a t z v ∂μ) = P s t u v

namespace VirtualKernelProductLaws
variable {τ X : Type*} [LinearOrder τ] [MeasurableSpace X] {n : ℕ}
    {μ : Measure X} {birth : Fin n → τ} {B F : τ → Fin n → X → ℝ}
    {P : τ → τ → X → X → ℝ} (H : VirtualKernelProductLaws μ birth B F P)
include H

/-- If the target level is no later than the integrated level, unborn terms
already vanish at the target. -/
theorem activeCorrection_eq_of_le {a t : τ} (ht : t ≤ a) (s : τ) (u v : X) :
    virtualActiveCorrection birth B F a s t u v = virtualKernelCorrection B F s t u v := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : birth i ≤ a
  · simp [hi]
  · have hit : ¬ birth i ≤ t := fun h => hi (h.trans ht)
    simp [hi,H.forward_zero t i hit v]

/-- Correction-correction multiplication remembers precisely the active sources. -/
theorem correction_mul_correction (s a t : τ) (u v : X) :
    Integrable (fun z => virtualKernelCorrection B F s a u z*virtualKernelCorrection B F a t z v) μ ∧
    (∫ z, virtualKernelCorrection B F s a u z*virtualKernelCorrection B F a t z v ∂μ) =
      virtualActiveCorrection birth B F a s t u v := by
  classical
  let G := fun (i j : Fin n) (z : X) => (B s i u*F t j v)*(F a i z*B a j z)
  have he (z : X) : virtualKernelCorrection B F s a u z*virtualKernelCorrection B F a t z v =
      ∑ i, ∑ j, G i j z := by
    unfold virtualKernelCorrection
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [G]
    ring
  have hint (i j : Fin n) : Integrable (G i j) μ := (H.pair a i j).1.const_mul _
  have hinner (i : Fin n) := integrable_finsetSum Finset.univ (fun j _ => hint i j)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hinner i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hinner i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j),Finset.sum_eq_single i]
  · dsimp [G]
    rw [integral_const_mul,(H.pair a i i).2,ite_eq_left rfl]
    split_ifs <;> simp_all
  · intro j _ hji
    dsimp [G]
    rw [integral_const_mul,(H.pair a i j).2,ite_eq_right hji.symm,mul_zero]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

/-- Propagating backward preserves every source column. -/
theorem propagation_mul_correction (s a t : τ) (u v : X) :
    Integrable (fun z => P s a u z*virtualKernelCorrection B F a t z v) μ ∧
    (∫ z, P s a u z*virtualKernelCorrection B F a t z v ∂μ) =
      if s < a then virtualKernelCorrection B F s t u v else 0 := by
  by_cases hsa : s < a
  · have he (z : X) : P s a u z*virtualKernelCorrection B F a t z v =
        ∑ i, (P s a u z*B a i z)*F t i v := by
      simp [virtualKernelCorrection,Finset.mul_sum,mul_assoc]
    have hi (i : Fin n) := (H.backward s a hsa i u).1.mul_const (F t i v)
    simp_rw [he]
    refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_mul_const,(H.backward s a hsa _ u).2]
    simp [hsa,virtualKernelCorrection]
  · simp [H.causal s a hsa,hsa]

/-- Propagating forward retains just those sources born by the integrated level. -/
theorem correction_mul_propagation (s a t : τ) (u v : X) :
    Integrable (fun z => virtualKernelCorrection B F s a u z*P a t z v) μ ∧
    (∫ z, virtualKernelCorrection B F s a u z*P a t z v ∂μ) =
      if a < t then virtualActiveCorrection birth B F a s t u v else 0 := by
  by_cases hat : a < t
  · have he (z : X) : virtualKernelCorrection B F s a u z*P a t z v =
        ∑ i, B s i u*(F a i z*P a t z v) := by
      simp [virtualKernelCorrection,Finset.sum_mul,mul_assoc]
    have hi (i : Fin n) := (H.forward a t hat i v).1.const_mul (B s i u)
    simp_rw [he]
    refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_const_mul,(H.forward a t hat _ v).2]
    simp only [hat,ite_true,virtualActiveCorrection,mul_ite,mul_zero]
  · simp [H.causal a t hat,hat]

/-- Two causal propagations compose only along strictly increasing levels. -/
theorem propagation_mul_propagation (s a t : τ) (u v : X) :
    Integrable (fun z => P s a u z*P a t z v) μ ∧
    (∫ z, P s a u z*P a t z v ∂μ) = if s < a ∧ a < t then P s t u v else 0 := by
  by_cases hsa : s < a <;> by_cases hat : a < t
  · simpa [hsa,hat] using H.chapman s a t hsa hat u v
  · simp [H.causal a t hat,hsa,hat]
  · simp [H.causal s a hsa,hsa,hat]
  · simp [H.causal s a hsa,hsa,hat]

/-- The diagonal trace is the number of sources born by that level. -/
theorem trace (a : τ) :
    Integrable (fun z => virtualExtendedKernel B F P a a z z) μ ∧
    (∫ z, virtualExtendedKernel B F P a a z z ∂μ) =
      ((Finset.univ.filter (fun i => birth i ≤ a)).card : ℝ) := by
  classical
  have hi (i : Fin n) : Integrable (fun z => B a i z*F a i z) μ := by
    simpa only [mul_comm] using (H.pair a i i).1
  simp only [virtualExtendedKernel,virtualKernelCorrection,H.causal a a (lt_irrefl a),sub_zero]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i : Fin n) : (∫ z, B a i z*F a i z ∂μ) = if birth i ≤ a then 1 else 0 := by
    simpa only [mul_comm] using ((H.pair a i i).2.trans (ite_eq_left rfl))
  simp_rw [he]
  simp

/-- The true two-leg multiplication law survives unequal source birth levels.
The correction-correction and correction-propagation active sums cancel when
`a<t`; in the other cases the inactive forward columns vanish already at `t`. -/
theorem product (s a t : τ) (u v : X) :
    Integrable (fun z => virtualExtendedKernel B F P s a u z*virtualExtendedKernel B F P a t z v) μ ∧
    (∫ z, virtualExtendedKernel B F P s a u z*virtualExtendedKernel B F P a t z v ∂μ) =
      (1-(if s<a then (1:ℝ) else 0)-(if a<t then (1:ℝ) else 0))*
        virtualExtendedKernel B F P s t u v := by
  obtain ⟨hCC,eCC⟩ := H.correction_mul_correction s a t u v
  obtain ⟨hPC,ePC⟩ := H.propagation_mul_correction s a t u v
  obtain ⟨hCP,eCP⟩ := H.correction_mul_propagation s a t u v
  obtain ⟨hPP,ePP⟩ := H.propagation_mul_propagation s a t u v
  have he (z : X) : virtualExtendedKernel B F P s a u z*virtualExtendedKernel B F P a t z v =
      virtualKernelCorrection B F s a u z*virtualKernelCorrection B F a t z v-
      virtualKernelCorrection B F s a u z*P a t z v-
      P s a u z*virtualKernelCorrection B F a t z v+P s a u z*P a t z v := by
    unfold virtualExtendedKernel
    ring
  simp_rw [he]
  refine ⟨((hCC.sub hCP).sub hPC).add hPP,?_⟩
  have hsum := integral_add ((hCC.sub hCP).sub hPC) hPP
  have hsub := integral_sub (hCC.sub hCP) hPC
  simp only [Pi.sub_apply] at hsum hsub
  rw [hsum,hsub,integral_sub hCC hCP,eCC,eCP,ePC,ePP]
  by_cases hsa : s<a <;> by_cases hat : a<t
  · simp only [hsa,hat,and_self,ite_true,virtualExtendedKernel]
    ring
  · rw [H.activeCorrection_eq_of_le (le_of_not_gt hat) s u v]
    simp only [hsa,hat,and_false,ite_false,ite_true,virtualExtendedKernel]
    ring
  · simp only [hsa,hat,false_and,ite_false,ite_true]
    ring
  · have hst : ¬ s<t := not_lt_of_ge ((le_of_not_gt hat).trans (le_of_not_gt hsa))
    rw [H.activeCorrection_eq_of_le (le_of_not_gt hat) s u v]
    simp [hsa,hat,virtualExtendedKernel,H.causal s t hst]

end VirtualKernelProductLaws
end MatrixBMDrift.AppendixB
