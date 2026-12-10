module

public import MatrixBMDrift.AppendixBArrayConfiguration
public import MatrixBMDrift.AppendixBVirtualKernelProduct
public import Mathlib.Order.Fin.Basic

/-! Literal order-preserving marks for the alternating BESQ array, transport
of all virtual kernel product laws, and finite-mark measurability. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MatrixBMDrift.AppendixB

/-- The exact physical finite levels, in their literal real array marks. -/
def besqSpatialMarksOrderIso (j : ℕ) : Fin (2*j+1) ≃o arrayLevelMarks (j+1) where
  toEquiv := (Fin.castOrderIso (by omega : 2*j+1 = 2*(j+1)-1)).toEquiv.trans
    (arrayLevelMarksEquiv (j+1))
  map_rel_iff' := by
    intro a b
    change ((a.val:ℝ) ≤ (b.val:ℝ)) ↔ a ≤ b
    exact Nat.cast_le

@[simp] theorem besqSpatialMarksOrderIso_val (j : ℕ) (a : Fin (2*j+1)) :
    (besqSpatialMarksOrderIso j a).val = (a.val:ℝ) := rfl

/-- All exact analytic product laws survive an order-preserving relabeling
of the levels. Integrability is transported with each identity. -/
theorem VirtualKernelProductLaws.relabel
    {τ σ X : Type*} [LinearOrder τ] [LinearOrder σ] [MeasurableSpace X] {n : ℕ}
    {μ : Measure X} {birth : Fin n → τ} {B F : τ → Fin n → X → ℝ}
    {P : τ → τ → X → X → ℝ}
    (H : VirtualKernelProductLaws μ birth B F P) (e : τ ≃o σ) :
    VirtualKernelProductLaws μ (fun i => e (birth i))
      (fun a => B (e.symm a)) (fun a => F (e.symm a))
      (fun a b => P (e.symm a) (e.symm b)) := by
  have hle (b : τ) (t : σ) : e b ≤ t ↔ b ≤ e.symm t := by
    constructor
    · intro h
      simpa only [e.symm_apply_apply] using e.symm.monotone h
    · intro h
      simpa only [e.apply_symm_apply] using e.monotone h
  constructor
  · intro t i hnot v
    exact H.forward_zero (e.symm t) i (fun h => hnot ((hle _ _).mpr h)) v
  · intro s t hnot u v
    exact H.causal (e.symm s) (e.symm t)
      (fun h => hnot (e.symm.lt_iff_lt.mp h)) u v
  · intro a i j
    simpa only [hle] using H.pair (e.symm a) i j
  · intro s a hsa i u
    exact H.backward (e.symm s) (e.symm a) (e.symm.strictMono hsa) i u
  · intro a t hat i v
    simpa only [hle] using H.forward (e.symm a) (e.symm t) (e.symm.strictMono hat) i v
  · intro s a t hsa hat u v
    exact H.chapman (e.symm s) (e.symm a) (e.symm t)
      (e.symm.strictMono hsa) (e.symm.strictMono hat) u v

/-- The active virtual births are exactly the initial finite interval of
size `(a+2)/2`, including the source born at an even physical level. -/
def besqSpatialActiveBirthEquiv {j : ℕ} (a : Fin (2*j+1)) :
    Fin ((a.val+2)/2) ≃ {i : Fin (j+1) // 2*i.val ≤ a.val} where
  toFun r := ⟨⟨r.val, by have := r.isLt; have := a.isLt; omega⟩, by
    change 2*r.val ≤ a.val
    have := r.isLt
    omega⟩
  invFun i := ⟨i.val.val, by have := i.property; omega⟩
  left_inv r := by ext; rfl
  right_inv i := by apply Subtype.ext; apply Fin.ext; rfl

/-- The concrete active-source count is the physical row width. -/
theorem besqSpatialActiveBirth_card {j : ℕ} (a : Fin (2*j+1)) :
    (Finset.univ.filter (fun i : Fin (j+1) => 2*i.val ≤ a.val)).card = (a.val+2)/2 := by
  have h := Fintype.card_congr (besqSpatialActiveBirthEquiv a)
  rw [Fintype.card_fin, Fintype.card_subtype] at h
  exact h.symm

/-- A scalar kernel with countably many measurable marks is jointly
measurable as soon as each fixed pair of marks is jointly measurable. -/
theorem measurable_markedKernel_of_fixed_levels
    {τ X : Type*} [MeasurableSpace τ] [Countable τ] [MeasurableSingletonClass τ]
    [MeasurableSpace X] (K : τ → X → τ → X → ℝ)
    (hK : ∀ a b, Measurable (fun p : X × X => K a p.1 b p.2)) :
    Measurable (fun p : (τ × X) × (τ × X) => K p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hm : Measurable (fun p : (τ × τ) × (X × X) => K p.1.1 p.2.1 p.1.2 p.2.2) :=
    measurable_from_prod_countable_right (fun a => hK a.1 a.2)
  exact hm.comp
    (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

end MatrixBMDrift.AppendixB
