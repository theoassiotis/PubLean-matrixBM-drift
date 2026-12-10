module
public import MatrixBMDrift.AppendixAGlobalConditionedGaugeTensorAlgebra

/-! # Genuine scalar smooth cutoffs for the finite gauge tensors -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- A genuine admissible scalar test which preserves a specified local germ
throughout a closed interval. -/
structure AppendixScalarLocalization (I : Set ℝ) (l u : ℝ) (g : ℝ → ℝ) where
  test : ℝ → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) test
  compact : HasCompactSupport test
  support : tsupport test ⊆ I
  local_eq : ∀ x ∈ Icc l u, test =ᶠ[𝓝 x] g

/-- Multiplication by a smooth bump supported in the regularity interval makes
an interval-smooth function globally smooth, with no extension axiom. -/
theorem contDiff_bump_mul_of_support {I : Set ℝ} (hI : IsOpen I)
    (χ g : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g I)
    (hsupp : tsupport χ ⊆ I) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => χ x * g x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ I
  · exact hχ.contDiffAt.mul (hg.contDiffAt (hI.mem_nhds hx))
  · have hn : x ∉ tsupport χ := fun h => hx (hsupp h)
    have hnb : (tsupport χ)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hn
    apply (contDiffAt_const : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℝ => (0 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [hnb] with y hy
    simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul]

/-- A compact interval with positive padding admits genuine smooth
localizations of every smooth function on the state interval. -/
theorem exists_appendixScalarLocalization_of_padding {I : Set ℝ} (hI : IsOpen I)
    {p l u q : ℝ} (hpl : p < l) (hlu : l ≤ u) (huq : u < q)
    (hseg : Icc p q ⊆ I) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g I) :
    Nonempty (AppendixScalarLocalization I l u g) := by
  let c := (p + q) / 2
  let R := (q - p) / 2
  let r := max |l - c| |u - c|
  have hpq : p < q := hpl.trans_le (hlu.trans huq.le)
  have hR : 0 < R := by dsimp [R]; linarith
  have hlR : |l - c| < R := by
    rw [abs_lt]
    dsimp [c,R]
    constructor <;> linarith
  have huR : |u - c| < R := by
    rw [abs_lt]
    dsimp [c,R]
    constructor <;> linarith
  have hrR : r < R := max_lt hlR huR
  have hr : 0 ≤ r := (abs_nonneg (l-c)).trans (le_max_left _ _)
  let χ : ContDiffBump c := ⟨(r+R)/2,R,by linarith,by linarith⟩
  have hsupport : tsupport χ ⊆ I := by
    rw [χ.tsupport_eq,Real.closedBall_eq_Icc]
    have hl : c-χ.rOut=p := by dsimp [χ,c,R]; ring
    have hu : c+χ.rOut=q := by dsimp [χ,c,R]; ring
    rwa [hl,hu]
  have hlocal (x : ℝ) (hx : x ∈ Icc l u) : χ =ᶠ[𝓝 x] 1 := by
    apply χ.eventuallyEq_one_of_mem_ball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have hl := abs_le.mp (show |l-c| ≤ r from le_max_left _ _)
    have hu := abs_le.mp (show |u-c| ≤ r from le_max_right _ _)
    change -((r+R)/2) < x-c ∧ x-c < (r+R)/2
    constructor <;> linarith [hx.1,hx.2]
  refine ⟨{
    test := fun x => χ x*g x
    smooth := contDiff_bump_mul_of_support hI χ g χ.contDiff hg hsupport
    compact := χ.hasCompactSupport.mul_right
    support := tsupport_mul_subset_left.trans hsupport
    local_eq := ?_ }⟩
  intro x hx
  filter_upwards [hlocal x hx] with y hy
  change χ y = 1 at hy
  simp only [hy,one_mul]

/-- No preselected padding is needed for a compact interval contained in an
open state set. -/
theorem exists_appendixScalarLocalization {I : Set ℝ} (hI : IsOpen I) {l u : ℝ}
    (hlu : l ≤ u) (hseg : Icc l u ⊆ I) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g I) :
    Nonempty (AppendixScalarLocalization I l u g) := by
  obtain ⟨ε,hε,hεI⟩ := Metric.isOpen_iff.mp hI l (hseg ⟨le_rfl,hlu⟩)
  obtain ⟨η,hη,hηI⟩ := Metric.isOpen_iff.mp hI u (hseg ⟨hlu,le_rfl⟩)
  apply exists_appendixScalarLocalization_of_padding hI
    (p := l-ε/2) (q := u+η/2) (by linarith) hlu (by linarith) _ g hg
  intro x hx
  by_cases hxl : x<l
  · apply hεI
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hxl)]
    linarith [hx.1]
  · by_cases hux : u<x
    · apply hηI
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hux)]
      linarith [hx.2]
    · exact hseg ⟨le_of_not_gt hxl,le_of_not_gt hux⟩

/-- Every permutation ratio times a smooth scalar factor has a genuine compact
scalar localization on each coordinate chart interval. -/
theorem DiffusionFamily.IsAdmissible.exists_appendixGaugeTensor_localizations
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate l u : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i)) :
    ∀ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      Nonempty (AppendixScalarLocalization D.interval (l i) (u i)
        (fun z => appendixGaugeTensorFactor D rate σ i z * f i z)) := by
  intro σ i
  apply exists_appendixScalarLocalization D.isOpen_interval (hlu i) (hseg i)
  exact (((hD.2 _ (hr (σ i))).eigenfunction_contDiffOn (hr (σ i))).div
    ((hD.2 _ (hr i)).eigenfunction_contDiffOn (hr i))
    (fun z hz => ((hD.2 _ (hr i)).2.2.1 z hz).ne')).mul (hf i).contDiffOn

end MatrixBMDrift
