module

public import InfiniteDyson.DenseSaddleCoreContoursGeometry

/-! A fixed compact carrier for all core loop traces and both finite
cut chords, avoiding every paired root and the origin. -/

@[expose] public section
open Set MeasureTheory
open scoped Topology BigOperators
namespace InfiniteDyson
noncomputable section

/-- All possible real source locations, including zero. -/
def denseCoreSource (a : ℕ → ℝ) (r : ℝ) : Prop :=
  r=0 ∨ ∃ j : ℕ, 1 ≤ j ∧ (r=a j ∨ r= -a j)

/-- A vertical line parameter, with derivative `I`. -/
def denseCoreCutPoint (x y : ℝ) : ℂ := (x:ℂ)+Complex.I*(y:ℂ)

/-- One carrier contains all fixed loops and every cut chord of height at most `M`. -/
def denseCoreCompactCarrier (a : ℕ → ℝ) (m : ℕ) (δ U M : ℝ) : Set ℂ :=
  (⋃ c ∈ denseCoreCenters a m, denseCoreLoopTrace c δ) ∪
    (denseCoreCutPoint U '' Icc (-M) M) ∪
    (denseCoreCutPoint (-U) '' Icc (-M) M)

theorem continuous_denseCoreCutPoint (x : ℝ) : Continuous (denseCoreCutPoint x) := by
  unfold denseCoreCutPoint
  fun_prop

theorem hasDerivAt_denseCoreCutPoint (x y : ℝ) :
    HasDerivAt (denseCoreCutPoint x) Complex.I y := by
  change HasDerivAt (fun y : ℝ => (x:ℂ)+Complex.I*(y:ℂ)) _ _
  simpa only [zero_add,mul_one,Complex.ofRealCLM_apply,Complex.ofReal_one,Pi.add_apply] using!
    (hasDerivAt_const y (x:ℂ)).add (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I)

theorem isCompact_denseCoreCompactCarrier (a : ℕ → ℝ) (m : ℕ) (δ U M : ℝ) :
    IsCompact (denseCoreCompactCarrier a m δ U M) := by
  exact (((denseCoreCenters a m).isCompact_biUnion (fun c _ => isCompact_denseCoreLoopTrace c δ)).union
    (isCompact_Icc.image (continuous_denseCoreCutPoint U))).union
    (isCompact_Icc.image (continuous_denseCoreCutPoint (-U)))

theorem denseCore_interval_endpoints_ne_source
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} {U δ c : ℝ}
    (hU : U < a (m+1)) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (hc : c ∈ denseCoreCenters a m) {r : ℝ} (hr : denseCoreSource a r) :
    c-δ ≠ r ∧ c+δ ≠ r := by
  have hi := denseCore_interval_isolates_root ha hU hδ hinside hsep hc hr
  constructor
  · intro he
    have hm : r ∈ Icc (c-δ) (c+δ) := by rw [← he]; constructor <;> linarith
    have hh := hi.mp hm
    linarith
  · intro he
    have hm : r ∈ Icc (c-δ) (c+δ) := by rw [← he]; constructor <;> linarith
    have hh := hi.mp hm
    linarith

theorem denseCore_cut_abs_ne_source
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} (hm : 1 ≤ m) {U : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) {r : ℝ} (hr : denseCoreSource a r) :
    |r| ≠ U := by
  have hU : 0 < U := (ha.1 m hm).trans hLeft
  rcases hr with rfl | ⟨j,hj,rfl | rfl⟩
  · simpa using hU.ne
  all_goals
    simp only [abs_neg,abs_of_pos (ha.1 j hj)]
    by_cases hjm : j ≤ m
    · exact ((ha.2.1.monotoneOn hj hm hjm).trans_lt hLeft).ne
    · exact (hRight.trans_le (ha.2.1.monotoneOn (by omega : 1 ≤ m+1) hj (by omega))).ne'

/-- The complete carrier avoids every source, uniformly over all row indices. -/
theorem denseCoreCompactCarrier_ne_source
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} (hm : 1 ≤ m) {U δ M : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|) :
    ∀ z ∈ denseCoreCompactCarrier a m δ U M, ∀ r : ℝ, denseCoreSource a r → z ≠ (r:ℂ) := by
  intro z hz r hr he
  have hU : 0 < U := (ha.1 m hm).trans hLeft
  rcases hz with (hz | ⟨y,hy,rfl⟩) | ⟨y,hy,rfl⟩
  · obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨hl,hright⟩ := denseCore_interval_endpoints_ne_source ha hRight hδ hinside hsep hc hr
    exact denseCoreLoopTrace_ne_real hl hright z hz he
  · have hh := congrArg Complex.re he
    simp [denseCoreCutPoint] at hh
    apply denseCore_cut_abs_ne_source ha hm hLeft hRight hr
    rw [← hh, abs_of_pos hU]
  · have hh := congrArg Complex.re he
    simp [denseCoreCutPoint] at hh
    apply denseCore_cut_abs_ne_source ha hm hLeft hRight hr
    rw [← hh, abs_neg, abs_of_pos hU]

 
theorem denseCoreCompactCarrier_paired_factor_ne_zero
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} (hm : 1 ≤ m) {U δ M : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|) :
    ∀ z ∈ denseCoreCompactCarrier a m δ U M, ∀ j : ℕ, 1-z^2/(a (j+1):ℂ)^2 ≠ 0 := by
  intro z hz j he
  have hne : (a (j+1):ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ha.1 _ (by omega)).ne')
  have hd : z^2/(a (j+1):ℂ)^2 = 1 := by linear_combination -he
  have hs : z^2 = (a (j+1):ℂ)^2 := (div_eq_one_iff_eq hne).mp hd
  have hp : (z-(a (j+1):ℂ))*(z+(a (j+1):ℂ))=0 := by linear_combination hs
  have hn := denseCoreCompactCarrier_ne_source ha hm hLeft hRight hδ hinside hsep z hz
  rcases mul_eq_zero.mp hp with hp | hp
  · exact hn (a (j+1)) (Or.inr ⟨j+1,by omega,Or.inl rfl⟩) (sub_eq_zero.mp hp)
  · apply hn (-a (j+1)) (Or.inr ⟨j+1,by omega,Or.inr rfl⟩)
    push_cast
    exact eq_neg_of_add_eq_zero_left hp

/-- Simultaneous construction of the fixed radius and the root-free compact carrier. -/
theorem exists_denseCoreCompactCarrier
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} (hm : 1 ≤ m) {U : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ c ∈ denseCoreCenters a m, |c|+δ < U) ∧
      (∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|) ∧
      IsCompact (denseCoreCompactCarrier a m δ U M) ∧
      (∀ z ∈ denseCoreCompactCarrier a m δ U M, z ≠ 0 ∧
        ∀ j : ℕ, 1-z^2/(a (j+1):ℂ)^2 ≠ 0) := by
  obtain ⟨δ,hδ,hδ1,hin,hsep⟩ := exists_denseCore_radius ha hm hLeft
  refine ⟨δ,hδ,hδ1,hin,hsep,isCompact_denseCoreCompactCarrier a m δ U M,?_⟩
  intro z hz
  exact ⟨denseCoreCompactCarrier_ne_source ha hm hLeft hRight hδ hin hsep z hz 0 (Or.inl rfl),
    denseCoreCompactCarrier_paired_factor_ne_zero ha hm hLeft hRight hδ hin hsep z hz⟩

end
end InfiniteDyson
