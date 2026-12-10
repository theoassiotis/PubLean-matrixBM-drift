module

public import MatrixBMDrift.AppendixBVirtualBiorthogonal

/-! Level signs convert positive spatial thresholds to the signed real links.
The virtual birth function and the terminal test retain their original values. -/

@[expose] public section
noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- A change of sign of the virtual forward column between birth and target. -/
def virtualSignedForward {τ X : Type*} {n : ℕ} (ε : τ → ℝ) (birth : Fin n → τ)
    (F : τ → Fin n → X → ℝ) (a : τ) (i : Fin n) (x : X) : ℝ :=
  (ε (birth i) * ε a) * F a i x

/-- A change of sign between a physical level and the terminal level. -/
def virtualSignedBackward {τ X : Type*} {n : ℕ} (ε : τ → ℝ) (last : τ)
    (B : τ → Fin n → X → ℝ) (a : τ) (i : Fin n) (x : X) : ℝ :=
  (ε a * ε last) * B a i x

/-- A physical transfer changes sign precisely when the two levels have
opposite accumulated signs. -/
def virtualSignedPropagation {τ X : Type*} (ε : τ → ℝ)
    (P : τ → τ → X → X → ℝ) (a b : τ) (x y : X) : ℝ :=
  (ε a * ε b) * P a b x y

/-- The raw pairing matrix carries just the fixed birth-to-terminal signs. -/
def virtualSignedPairing {τ : Type*} {n : ℕ} (ε : τ → ℝ) (birth : Fin n → τ) (last : τ)
    (G : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (ε (birth i) * ε last) * G i j

/-- The change of signs preserves invertibility of the actual pairing. -/
theorem virtualSignedPairing_det_ne_zero {τ : Type*} {n : ℕ} (ε : τ → ℝ)
    (hε : ∀ a, ε a * ε a = 1) (birth : Fin n → τ) (last : τ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.det ≠ 0) :
    (virtualSignedPairing ε birth last G).det ≠ 0 := by
  have hn (a : τ) : ε a ≠ 0 := by
    intro h
    have := hε a
    simp [h] at this
  rw [virtualSignedPairing, Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero (hn _) (hn _)) hG

/-- All of the raw integrable scalar laws retain their exact form after the
change of level signs. The two occurrences of every internal sign cancel. -/
theorem RawVirtualKernelProductLaws.withSigns {τ X : Type*} [LinearOrder τ]
    [MeasurableSpace X] {n : ℕ} {μ : Measure X}
    {birth : Fin n → τ} {B F : τ → Fin n → X → ℝ} {P : τ → τ → X → X → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} (H : RawVirtualKernelProductLaws μ birth B F P G)
    (ε : τ → ℝ) (hε : ∀ a, ε a * ε a = 1) (last : τ) :
    RawVirtualKernelProductLaws μ birth (virtualSignedBackward ε last B)
      (virtualSignedForward ε birth F) (virtualSignedPropagation ε P)
      (virtualSignedPairing ε birth last G) := by
  have hcancel (u v z : τ) :
      (ε u * ε v) * (ε v * ε z) = ε u * ε z := by
    calc
      _ = (ε u * ε z) * (ε v * ε v) := by ring
      _ = _ := by rw [hε, mul_one]
  constructor
  · intro a i ha x
    rw [virtualSignedForward, H.forward_zero a i ha x, mul_zero]
  · intro a b hab x y
    rw [virtualSignedPropagation, H.causal a b hab x y, mul_zero]
  · intro a i j
    have he (z : X) :
        virtualSignedForward ε birth F a i z * virtualSignedBackward ε last B a j z =
          (ε (birth i) * ε last) * (F a i z * B a j z) := by
      unfold virtualSignedForward virtualSignedBackward
      rw [← hcancel (birth i) a last]
      ring
    simp_rw [he]
    refine ⟨(H.pair a i j).1.const_mul _, ?_⟩
    rw [integral_const_mul, (H.pair a i j).2]
    by_cases hi : birth i ≤ a <;> simp [virtualSignedPairing, hi]
  · intro a b hab i x
    have he (z : X) :
        virtualSignedPropagation ε P a b x z * virtualSignedBackward ε last B b i z =
          (ε a * ε last) * (P a b x z * B b i z) := by
      unfold virtualSignedPropagation virtualSignedBackward
      rw [← hcancel a b last]
      ring
    simp_rw [he]
    refine ⟨(H.backward a b hab i x).1.const_mul _, ?_⟩
    rw [integral_const_mul,(H.backward a b hab i x).2]
    rfl
  · intro a b hab i y
    have he (z : X) :
        virtualSignedForward ε birth F a i z * virtualSignedPropagation ε P a b z y =
          (ε (birth i) * ε b) * (F a i z * P a b z y) := by
      unfold virtualSignedForward virtualSignedPropagation
      rw [← hcancel (birth i) a b]
      ring
    simp_rw [he]
    refine ⟨(H.forward a b hab i y).1.const_mul _, ?_⟩
    rw [integral_const_mul, (H.forward a b hab i y).2]
    by_cases hi : birth i ≤ a <;> simp [virtualSignedForward, hi]
  · intro a b c hab hbc x y
    have he (z : X) :
        virtualSignedPropagation ε P a b x z * virtualSignedPropagation ε P b c z y =
          (ε a * ε c) * (P a b x z * P b c z y) := by
      unfold virtualSignedPropagation
      rw [← hcancel a b c]
      ring
    simp_rw [he]
    refine ⟨(H.chapman a b c hab hbc x y).1.const_mul _, ?_⟩
    rw [integral_const_mul, (H.chapman a b c hab hbc x y).2]
    rfl

end MatrixBMDrift.AppendixB
