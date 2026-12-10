module

public import InfiniteDyson.DenseSaddleZContourSignedCover
public import InfiniteDyson.DenseSaddleZContourNativePairs
public import InfiniteDyson.DenseSaddleCoreContoursCuts

/-! Actual fixed-core plus positive and reflected-negative tail contour
cover, with the exact finite source residue sum. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson

/-- Literal contour decomposition into the two saddle tails and the fixed
triangular core loops. -/
def denseSaddleSourceZContourIntegral (a : ℕ → ℝ) (m : ℕ) (δ : ℝ)
    (f : ℂ → ℂ) (H H' : ℝ → ℝ) (U R : ℝ) : ℂ :=
  denseSaddleZContourIntegral f H H' U R +
    denseSaddleReflectedZContourIntegral f H H' U R +
    ∑ c ∈ denseCoreCenters a m,
      denseSaddleZContourIntegral f (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ)

/-- Complete residue cover for genuine finite source roots. The fixed
core geometry is consumed explicitly; neither coverage nor multiplicity
is an additional premise. -/
theorem denseSaddleSourceZContourIntegral_finite_rational
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) {m : ℕ} (hm : 1 ≤ m) {U R δ : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (b : ι → ℝ) (hb : Function.Injective b)
    (hSource : ∀ i, denseCoreSource a (b i)) (hBound : ∀ i, |b i| < R)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {w : ℂ} (hw : R < w.re)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleSourceZContourIntegral a m δ (denseSaddleFiniteRationalIntegrand b F w)
      H H' U R =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i, finiteLagrangeWeight Finset.univ (fun i => (b i : ℂ)) i w * F (b i : ℂ) := by
  classical
  have hU : 0 < U := (ha.1 m hm).trans hLeft
  have hCut (i : ι) := denseCore_cut_abs_ne_source ha hm hLeft hRight (hSource i)
  have hUa (i : ι) : b i ≠ U := fun h => hCut i (by rw [h, abs_of_pos hU])
  have hUaNeg (i : ι) : b i ≠ -U := fun h => hCut i (by rw [h, abs_neg, abs_of_pos hU])
  have hRa (i : ι) : b i ≠ R := fun h => (not_le_of_gt (hBound i)) (by rw [h]; exact le_abs_self R)
  have hRaNeg (i : ι) : b i ≠ -R := fun h => (not_le_of_gt (hBound i)) (by rw [h, abs_neg]; exact le_abs_self R)
  have hPosInt := denseSaddleZContourIntegral_finite_rational b hb hF hUR hw
    hUa hRa hH hPos hZero hdH hiH
  have hNegInt := denseSaddleReflectedZContourIntegral_finite_rational b hb hF hUR
    (show -U < w.re by linarith) hUaNeg hRaNeg hH hPos hZero hdH hiH
  let S := Finset.univ.filter (fun i : ι => b i ∈ denseCoreCenters a m)
  have hCoreInt := sum_denseSaddleZContourIntegral_finite_rational b hb hF S
    (fun c : ↥(denseCoreCenters a m) => denseCoreHeight c.val δ)
    (fun _ _ => (-1 : ℝ)) (fun c => c.val-δ) (fun c => c.val+δ) w
    (fun _ => by linarith)
    (fun c => by linarith [hinside c.val c.property, le_abs_self c.val])
    (fun c i => (denseCore_interval_endpoints_ne_source ha hRight hδ hinside hsep
      c.property (hSource i)).1.symm)
    (fun c i => (denseCore_interval_endpoints_ne_source ha hRight hδ hinside hsep
      c.property (hSource i)).2.symm)
    (fun c => (continuous_denseCoreHeight c.val δ).continuousOn)
    (fun c u hu => by unfold denseCoreHeight; linarith [hu.2])
    (fun c => by simp [denseCoreHeight])
    (fun c u _ => hasDerivAt_denseCoreHeight c.val δ u)
    (fun _ => intervalIntegrable_const)
    (by
      intro i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c,hc⟩
        exact (denseCore_intervals_cover_sources ha hRight hδ hinside hsep (hSource i)).mp
          ⟨c.val,c.property,hc⟩
      · intro hi
        obtain ⟨c,hc,hcInt⟩ :=
          (denseCore_intervals_cover_sources ha hRight hδ hinside hsep (hSource i)).mpr hi
        exact ⟨⟨c,hc⟩,hcInt⟩)
    (by
      intro i c d hc hd
      have heC := (denseCore_interval_isolates_root ha hRight hδ hinside hsep
        c.property (hSource i)).mp ⟨hc.1.le,hc.2.le⟩
      have heD := (denseCore_interval_isolates_root ha hRight hδ hinside hsep
        d.property (hSource i)).mp ⟨hd.1.le,hd.2.le⟩
      exact Subtype.ext (heC.symm.trans heD))
  have hCoreInt' : (∑ c ∈ denseCoreCenters a m,
      denseSaddleZContourIntegral (denseSaddleFiniteRationalIntegrand b F w)
        (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ∑ i,
        if b i ∈ denseCoreCenters a m then
          finiteLagrangeWeight Finset.univ (fun i => (b i : ℂ)) i w * F (b i : ℂ) else 0 := by
    rw [← Finset.sum_coe_sort (denseCoreCenters a m) (fun c =>
      denseSaddleZContourIntegral (denseSaddleFiniteRationalIntegrand b F w)
        (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ))]
    simpa only [S, Finset.sum_filter] using hCoreInt
  unfold denseSaddleSourceZContourIntegral
  rw [hPosInt, hNegInt, hCoreInt', ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hCore : b i ∈ denseCoreCenters a m ↔ |b i| < U := by
    constructor
    · exact fun hi => (abs_le_of_mem_denseCoreCenters ha hm hi).trans_lt hLeft
    · intro hi
      rcases hSource i with h | ⟨j,hj,hr⟩
      · rw [h]; simp [denseCoreCenters]
      · exact paired_root_mem_denseCoreCenters_of_abs_lt_cut ha hRight hj hr hi
  have hUpper := (le_abs_self (b i)).trans_lt (hBound i)
  have hLower := (neg_le_abs (b i)).trans_lt (hBound i)
  by_cases hP : U < b i
  · have hN : ¬(-R < b i ∧ b i < -U) := by intro h; linarith [h.2]
    have hC : b i ∉ denseCoreCenters a m := by
      intro h
      have hh := (hCore.mp h)
      linarith [le_abs_self (b i)]
    have hPF : U < b i ∧ b i < R := ⟨hP,hUpper⟩
    simp only [ite_eq_left hPF, ite_eq_right hN, ite_eq_right hC, add_zero]
  · by_cases hN : b i < -U
    · have hP' : ¬(U < b i ∧ b i < R) := fun h => hP h.1
      have hC : b i ∉ denseCoreCenters a m := by
        intro h
        have hh := hCore.mp h
        linarith [neg_le_abs (b i)]
      have hNF : -R < b i ∧ b i < -U := ⟨by linarith, hN⟩
      simp only [ite_eq_left hNF, ite_eq_right hP', ite_eq_right hC,
        zero_add, add_zero]
    · have hC : b i ∈ denseCoreCenters a m := hCore.mpr (lt_of_le_of_ne
        (abs_le.mpr ⟨by linarith, le_of_not_gt hP⟩) (hCut i))
      have hP' : ¬(U < b i ∧ b i < R) := fun h => hP h.1
      have hN' : ¬(-R < b i ∧ b i < -U) := fun h => hN h.2
      simp only [ite_eq_left hC, ite_eq_right hP', ite_eq_right hN', zero_add]

/-- Each native paired/optional-origin node is a literal source root. -/
theorem denseSaddleNativePoleNode_source (a : ℕ → ℝ) (origin : Bool) (N : ℕ)
    (i : denseSaddleNativePoleIndex origin N) : denseCoreSource a (denseSaddleNativePoleNode a origin N i) := by
  rcases i with i | ⟨j,b⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨j.val+1, by omega, ?_⟩
    cases b <;> simp [denseSaddleNativePoleNode]

/-- Every native finite source lies in the exact closed spatial row
window, including zero when it is present. -/
theorem denseSaddleNativePoleNode_abs_le {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) {N : ℕ} (hN : 1 ≤ N) (i : denseSaddleNativePoleIndex origin N) :
    |denseSaddleNativePoleNode a origin N i| ≤ a N := by
  rcases i with i | ⟨j,b⟩
  · simpa [denseSaddleNativePoleNode] using (ha.1 N hN).le
  · have hj : 1 ≤ j.val + 1 := by omega
    have hBound := ha.2.1.monotoneOn hj hN (by omega : j.val+1 ≤ N)
    cases b <;> simpa [denseSaddleNativePoleNode, abs_of_pos (ha.1 _ hj)] using hBound

/-- Exact source contour cover on the native finite tuple, retaining
both signs and the optional origin. All real-pole cover facts follow
from the literal source sequence and the fixed core geometry. -/
theorem denseSaddleSourceZContourIntegral_native
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {U R δ : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R) (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {w : ℂ} (hw : R < w.re)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleSourceZContourIntegral a m δ
      (fun z => F z * ((w-z)⁻¹ *
        (denseSaddleNativePolynomial a origin N w / denseSaddleNativePolynomial a origin N z)))
      H H' U R =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i : denseSaddleNativePoleIndex origin N,
          finiteLagrangeWeight Finset.univ (fun i => (denseSaddleNativePoleNode a origin N i : ℂ)) i w *
            F (denseSaddleNativePoleNode a origin N i : ℂ) := by
  have hh := denseSaddleSourceZContourIntegral_finite_rational ha hm hLeft hRight hUR hδ hinside hsep
    (denseSaddleNativePoleNode a origin N) (denseSaddleNativePoleNode_injective ha origin N)
    (denseSaddleNativePoleNode_source a origin N)
    (fun i => (denseSaddleNativePoleNode_abs_le ha origin hN i).trans_lt hR)
    hF hw hH hPos hZero hdH hiH
  have he : denseSaddleFiniteRationalIntegrand (denseSaddleNativePoleNode a origin N) F w =
      (fun z => F z * ((w-z)⁻¹ *
        (denseSaddleNativePolynomial a origin N w / denseSaddleNativePolynomial a origin N z))) := by
    funext z
    unfold denseSaddleFiniteRationalIntegrand
    rw [prod_denseSaddleNativePoleNode_ratio ha origin N w z]
  rwa [he] at hh

end InfiniteDyson
