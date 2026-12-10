module

public import InfiniteDyson.DenseSaddleCoreContoursCarrier

/-! Core-loop and cut-chord membership, literal cut derivatives, and
uniform length bounds on the fixed compact carrier. -/

@[expose] public section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson
noncomputable section

/-- A variable-height vertical closing chord at a fixed real cut. -/
def denseCoreCutChord (x h : ℝ) : ℝ → ℂ :=
  finiteContourSegment (denseCoreCutPoint x h) (denseCoreCutPoint x (-h))

def denseCoreCutChordTangent (h : ℝ) : ℂ := -(2*h:ℝ)*Complex.I

theorem denseCoreCutChord_formula (x h r : ℝ) :
    denseCoreCutChord x h r = denseCoreCutPoint x (h-2*h*r) := by
  unfold denseCoreCutChord finiteContourSegment denseCoreCutPoint
  push_cast
  ring

theorem continuous_denseCoreCutChord (x h : ℝ) : Continuous (denseCoreCutChord x h) := by
  unfold denseCoreCutChord finiteContourSegment
  fun_prop

theorem hasDerivAt_denseCoreCutChord (x h r : ℝ) :
    HasDerivAt (denseCoreCutChord x h) (denseCoreCutChordTangent h) r := by
  let A := denseCoreCutPoint x h
  let B := denseCoreCutPoint x (-h)
  change HasDerivAt (fun s : ℝ => A+(s:ℂ)*(B-A)) (denseCoreCutChordTangent h) r
  have hd : HasDerivAt (fun s : ℝ => A+(s:ℂ)*(B-A)) (B-A) r := by
    simpa only [zero_add,one_mul,Complex.ofRealCLM_apply,Complex.ofReal_one,Pi.add_apply] using!
      (hasDerivAt_const r A).add (Complex.ofRealCLM.hasDerivAt.mul_const (B-A))
  convert hd using 1
  dsimp [A,B,denseCoreCutPoint,denseCoreCutChordTangent]
  push_cast
  ring

theorem norm_denseCoreCutChordTangent {h : ℝ} (hh : 0 ≤ h) :
    ‖denseCoreCutChordTangent h‖ = 2*h := by
  simp [denseCoreCutChordTangent, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]

theorem denseCoreCutChord_length_le {h M : ℝ} (hh : 0 ≤ h) (hM : h ≤ M) :
    (∫ r in (0:ℝ)..1, ‖denseCoreCutChordTangent h‖) ≤ 2*M := by
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [norm_denseCoreCutChordTangent hh]
  linarith

theorem denseCoreLoopTrace_subset_carrier (a : ℕ → ℝ) (m : ℕ) (δ U M : ℝ)
    {c : ℝ} (hc : c ∈ denseCoreCenters a m) :
    denseCoreLoopTrace c δ ⊆ denseCoreCompactCarrier a m δ U M := by
  intro z hz
  exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨c,hc,hz⟩))

theorem denseCoreGraph_mem_carrier (a : ℕ → ℝ) (m : ℕ) (δ U M : ℝ)
    {c sign r : ℝ} (hc : c ∈ denseCoreCenters a m) (hs : sign=1 ∨ sign= -1)
    (hr : r ∈ Icc (c-δ) (c+δ)) :
    denseCoreGraph c δ sign r ∈ denseCoreCompactCarrier a m δ U M := by
  apply denseCoreLoopTrace_subset_carrier a m δ U M hc
  rcases hs with rfl | rfl
  · exact Or.inl (Or.inl ⟨r,hr,rfl⟩)
  · exact Or.inl (Or.inr ⟨r,hr,rfl⟩)

theorem denseCoreChord_mem_carrier (a : ℕ → ℝ) (m : ℕ) (δ U M : ℝ)
    {c r : ℝ} (hc : c ∈ denseCoreCenters a m) (hr : r ∈ Icc (0:ℝ) 1) :
    denseCoreChord c δ r ∈ denseCoreCompactCarrier a m δ U M :=
  denseCoreLoopTrace_subset_carrier a m δ U M hc (Or.inr ⟨r,hr,rfl⟩)

/-- Every actual cut chord of height at most `M` lies in the same fixed carrier. -/
theorem denseCoreCutChord_mem_carrier (a : ℕ → ℝ) (m : ℕ) (δ U M : ℝ)
    {x h r : ℝ} (hx : x=U ∨ x= -U) (hh : 0 ≤ h) (hM : h ≤ M)
    (hr : r ∈ Icc (0:ℝ) 1) :
    denseCoreCutChord x h r ∈ denseCoreCompactCarrier a m δ U M := by
  rw [denseCoreCutChord_formula]
  have hi : h-2*h*r ∈ Icc (-M) M := by
    constructor <;> nlinarith [hr.1,hr.2]
  rcases hx with rfl | rfl
  · exact Or.inl (Or.inr ⟨h-2*h*r,hi,rfl⟩)
  · exact Or.inr ⟨h-2*h*r,hi,rfl⟩

/-- The interval endpoints and every intervening coordinate remain strictly
inside the two fixed cuts. -/
theorem denseCore_interval_subset_between_cuts {c δ U : ℝ}
    (hinside : |c|+δ < U) : Icc (c-δ) (c+δ) ⊆ Ioo (-U) U := by
  intro r hr
  constructor <;> linarith [hr.1,hr.2,neg_abs_le c,le_abs_self c]

/-- The finite sum of actual core-loop lengths is independent of the row. -/
theorem sum_denseCoreLoop_length_le (a : ℕ → ℝ) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ c ∈ denseCoreCenters a m,
      ((∫ r in (c-δ)..(c+δ), ‖denseCoreGraphTangent 1‖) +
       (∫ r in (c-δ)..(c+δ), ‖denseCoreGraphTangent (-1)‖) +
       (∫ r in (0:ℝ)..1, ‖denseCoreChordTangent δ‖))) ≤
      (denseCoreCenters a m).card*(12*δ) := by
  calc
    _ ≤ ∑ _c ∈ denseCoreCenters a m, 12*δ := Finset.sum_le_sum (fun c _ => denseCoreLoop_length_le hδ)
    _ = _ := by simp [nsmul_eq_mul]

end
end InfiniteDyson
