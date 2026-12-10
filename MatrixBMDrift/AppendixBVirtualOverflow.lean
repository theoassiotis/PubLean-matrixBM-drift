module

public import MatrixBMDrift.AppendixBVariableGridLawAssembly
public import MatrixBMDrift.AppendixBMixedOverflow

/-! The active virtual sources give the precise capacity of each array mark. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix InfiniteDyson
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- More than the number of active sources at a mark forces the virtual
extended determinant to vanish, by the actual forward-before-birth and
causality laws. -/
theorem VirtualKernelProductLaws.det_eq_zero_of_overflow
    {τ X : Type*} [LinearOrder τ] [MeasurableSpace X] {n k : ℕ}
    {μ : Measure X} {birth : Fin n → τ} {B F : τ → Fin n → X → ℝ}
    {P : τ → τ → X → X → ℝ} (H : VirtualKernelProductLaws μ birth B F P)
    (mark : Fin k → τ) (z : Fin k → X) (a : τ)
    (hover : (Finset.univ.filter (fun i => birth i ≤ a)).card <
      (Finset.univ.filter (fun i => mark i = a)).card) :
    (Matrix.of fun i j => virtualExtendedKernel B F P (mark i) (mark j)
      (z i) (z j)).det = 0 := by
  let L : Matrix (Fin k) (Fin n) ℝ := fun i q => B (mark i) q (z i)
  let U : Matrix (Fin n) (Fin k) ℝ := fun q j => F (mark j) q (z j)
  let T : Matrix (Fin k) (Fin k) ℝ := fun i j => P (mark i) (mark j) (z i) (z j)
  have hT (i j : Fin k) (hij : ¬ mark i < mark j) : T i j = 0 :=
    H.causal _ _ hij _ _
  let active := Finset.univ.filter (fun i => birth i ≤ a)
  have hU (i : Fin n) (j : Fin k) (hi : i ∉ active) (hj : mark j ≤ a) : U i j = 0 := by
    have hia : ¬ birth i ≤ a := by simpa [active] using hi
    exact H.forward_zero _ _ (fun h => hia (h.trans hj)) _
  have heq : (Matrix.of fun i j => virtualExtendedKernel B F P (mark i) (mark j)
      (z i) (z j)) = L * U - T := by
    ext i j
    change virtualExtendedKernel B F P (mark i) (mark j) (z i) (z j) =
      (L * U) i j - T i j
    rw [Matrix.mul_apply]
    rfl
  rw [heq]
  exact det_mul_sub_causal_eq_zero_of_active_overflow mark L U T hT a active hU
    (by simpa only [active] using hover)


/-- Scalar virtual transfers yield the factorial determinant formula on
the actual dependent-grid carrier with each capacity equal to its number
of active sources. -/
theorem expectedFactorialMeasure_virtualOrderedLaw (J : Finset ℝ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] {n : ℕ}
    (birth : Fin n → J) (B F : J → Fin n → ℝ → ℝ)
    (P : J → J → ℝ → ℝ → ℝ) (H : VirtualKernelProductLaws μ birth B F P)
    (capacity : J → ℕ) (hcap : ∀ a, capacity a = (Finset.univ.filter (fun i => birth i ≤ a)).card)
    (hK : Measurable (fun p : (J × ℝ) × (J × ℝ) =>
      virtualExtendedKernel B F P p.1.1 p.2.1 p.1.2 p.2.2))
    (density : ((a : J) → Fin (capacity a) → ℝ) → ℝ)
    (hd : ∀ y, density y = (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
      virtualExtendedKernel B F P a.1 b.1 (y a.1 a.2) (y b.1 b.2)).det)
    (hdm : Measurable density)
    (hi : Integrable density (variableGridOrderedReference J capacity μ))
    (hn : ∀ᵐ y ∂variableGridOrderedReference J capacity μ, 0 ≤ density y)
    (k : ℕ) :
    let K s u t v := virtualExtendedKernel B F P s t u v
    (∀ᵐ u ∂gridMarkedReference J k μ, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure
      ((variableGridOrderedLaw J capacity μ density).map (dependentGridConfigurationPath J capacity))
      J k = (gridMarkedReference J k μ).withDensity
        (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  dsimp only
  have hcapacity := funext hcap
  subst capacity
  let K := fun s u t v => virtualExtendedKernel B F P s t u v
  have hr := variableMarkedScalarRecursion_of_virtualKernelProductLaws μ birth B F P H
  have hrec : VariableMarkedScalarRecursion μ K
      (fun a => (Finset.univ.filter (fun i => birth i ≤ a)).card) :=
    (variableMarkedScalarRecursion_decidableEq_irrel
      (inferInstance : LinearOrder J).toDecidableEq inferInstance μ K _).mp hr
  refine expectedFactorialMeasure_variableGridOrderedLaw J _ μ K hK hrec
    density hd hdm hi hn k ?_
  intro u hu
  obtain ⟨a,ha⟩ := hu
  apply H.det_eq_zero_of_overflow (fun i => (u i).1) (fun i => (u i).2) a
  unfold markCount at ha
  convert ha using 2
  congr 1

end MatrixBMDrift.AppendixB
