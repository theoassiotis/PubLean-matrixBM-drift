module

public import InfiniteDyson.FiniteGapDrift
public import InfiniteDyson.FiniteDysonInputs
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! The deterministic finite summed-gap identities in Step 3 of the proof of
Assiotis–Li, Lemma 8.17, arXiv:2609.26386v1, equations (8.36)–(8.39).
Integer gap index `i` represents the half-integer `i+1/2`. The stochastic block
and Bessel estimates needed for the full displacement theorem remain separate. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- The nonnegative interior interaction (8.36), in particle coordinates. -/
def summedGapUpper (x : ℤ → ℝ) (r s : ℤ) : ℝ :=
  1 / 2 * ∑ i ∈ Finset.Ioc r s, (x i - x r)⁻¹ +
  1 / 2 * ∑ i ∈ Finset.Ico r s, (x s - x i)⁻¹

/-- The exterior compression (8.37). The split into the two physical sides
is proved below; the masked form also applies to arbitrary active supersets. -/
def summedGapLower (J : Finset ℤ) (x : ℤ → ℝ) (r s : ℤ) : ℝ :=
  1 / 2 * ∑ i ∈ J \ Finset.Icc r s,
    (x s - x r) / (|x s - x i| * |x r - x i|)

/-- The interior endpoint drift difference is twice (8.36). -/
theorem finiteDrift_internal_difference_eq_summedGapUpper
    (x : ℤ → ℝ) {r s : ℤ} (hrs : r ≤ s) :
    finiteDrift (Finset.Icc r s) x s - finiteDrift (Finset.Icc r s) x r =
      2 * summedGapUpper x r s := by
  rw [finiteDrift_eq_sum, finiteDrift_eq_sum]
  have hs : (∑ i ∈ Finset.Icc r s, (x s - x i)⁻¹) =
      ∑ i ∈ Finset.Ico r s, (x s - x i)⁻¹ := by
    rw [Finset.sum_Icc_eq_sum_Ico_add (fun i => (x s - x i)⁻¹) hrs]
    simp
  have hr : (∑ i ∈ Finset.Icc r s, (x r - x i)⁻¹) =
      -(∑ i ∈ Finset.Ioc r s, (x i - x r)⁻¹) := by
    have hremove : (∑ i ∈ Finset.Ioc r s, (x r - x i)⁻¹) =
        ∑ i ∈ Finset.Icc r s, (x r - x i)⁻¹ := by
      apply Finset.sum_subset
      · intro i hi
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hi).1.le, (Finset.mem_Ioc.mp hi).2⟩
      · intro i hi hnot
        have : i = r := by
          simp only [Finset.mem_Icc, Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi hnot
          omega
        simp [this]
    rw [← hremove]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← neg_sub, inv_neg]
  rw [hs, hr]
  unfold summedGapUpper
  ring

/-- Exact endpoint drift telescoping, with the source factor two. -/
theorem finiteDrift_difference_eq_summedGapUpper_sub_lower
    {J : Finset ℤ} {x : ℤ → ℝ} {r s : ℤ}
    (hrs : r < s) (hsub : Finset.Icc r s ⊆ J)
    (hx : StrictMonoOn x (↑J : Set ℤ)) :
    finiteDrift J x s - finiteDrift J x r =
      2 * (summedGapUpper x r s - summedGapLower J x r s) := by
  let f := fun k => (x s - x k)⁻¹ - (x r - x k)⁻¹
  have hs : (∑ k ∈ J, f k) = (∑ k ∈ Finset.Icc r s, f k) +
      ∑ k ∈ J \ Finset.Icc r s, f k := by
    rw [add_comm]
    exact (Finset.sum_sdiff hsub).symm
  have hext (k : ℤ) (hk : k ∈ J \ Finset.Icc r s) :
      f k = -(x s - x r) / (|x s - x k| * |x r - x k|) := by
    apply reciprocal_difference_eq_neg_compression
      (hx (hsub (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩))
        (hsub (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩)) hrs)
    have hkJ := (Finset.mem_sdiff.mp hk).1
    have hkout := (Finset.mem_sdiff.mp hk).2
    simp only [Finset.mem_Icc, not_and_or, not_le] at hkout
    rcases hkout with hklt | hkgt
    · exact Or.inl (hx hkJ (hsub (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩)) hklt)
    · exact Or.inr (hx (hsub (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩)) hkJ hkgt)
  have hsum : (∑ k ∈ J \ Finset.Icc r s, f k) =
      -(∑ k ∈ J \ Finset.Icc r s, (x s - x r) / (|x s - x k| * |x r - x k|)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk => by simpa only [neg_div] using hext k hk
  rw [finiteDrift_eq_sum, finiteDrift_eq_sum, ← Finset.sum_sub_distrib]
  change (∑ k ∈ J, f k) = _
  rw [hs, hsum]
  have hint := finiteDrift_internal_difference_eq_summedGapUpper x hrs.le
  rw [finiteDrift_eq_sum, finiteDrift_eq_sum, ← Finset.sum_sub_distrib] at hint
  change (∑ k ∈ Finset.Icc r s, f k) = _ at hint
  rw [hint]
  unfold summedGapLower
  ring

/-- Both interactions in (8.36)–(8.37) are nonnegative. -/
theorem summedGapUpper_lower_nonneg
    {J : Finset ℤ} {x : ℤ → ℝ} {r s : ℤ}
    (hrs : r < s) (hsub : Finset.Icc r s ⊆ J)
    (hx : StrictMonoOn x (↑J : Set ℤ)) :
    0 ≤ summedGapUpper x r s ∧ 0 ≤ summedGapLower J x r s := by
  have hr : r ∈ J := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩)
  have hs : s ∈ J := hsub (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩)
  constructor
  · unfold summedGapUpper
    apply add_nonneg
    · apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro i hi
      have hi' := Finset.mem_Ioc.mp hi
      exact inv_nonneg.mpr (sub_nonneg.mpr
        (hx hr (hsub (Finset.mem_Icc.mpr ⟨hi'.1.le, hi'.2⟩)) hi'.1).le)
    · apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      exact inv_nonneg.mpr (sub_nonneg.mpr
        (hx (hsub (Finset.mem_Icc.mpr ⟨hi'.1, hi'.2.le⟩)) hs hi'.2).le)
  · unfold summedGapLower
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (sub_nonneg.mpr (hx hr hs hrs).le) (mul_nonneg (abs_nonneg _) (abs_nonneg _))


/-- Exact left/right physical-boundary form of (8.37). -/
theorem summedGapLower_Icc_eq_sides {L U r s : ℤ} {x : ℤ → ℝ}
    (hL : L ≤ r) (hrs : r < s) (hU : s ≤ U)
    (hx : StrictMonoOn x (Set.Icc L U)) :
    summedGapLower (Finset.Icc L U) x r s =
      1 / 2 * ∑ i ∈ Finset.Ico L r,
        (x s - x r) / ((x r - x i) * (x s - x i)) +
      1 / 2 * ∑ i ∈ Finset.Ioc s U,
        (x s - x r) / ((x i - x r) * (x i - x s)) := by
  have hset : Finset.Icc L U \ Finset.Icc r s = Finset.Ico L r ∪ Finset.Ioc s U := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdis : Disjoint (Finset.Ico L r) (Finset.Ioc s U) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ioc.mp hj
    omega
  unfold summedGapLower
  rw [hset, Finset.sum_union hdis, mul_add]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hir : x i < x r := hx ⟨hi'.1, by omega⟩ ⟨hL, by omega⟩ hi'.2
    have his : x i < x s := hx ⟨hi'.1, by omega⟩ ⟨by omega, hU⟩ (by omega)
    rw [abs_of_pos (sub_pos.mpr his), abs_of_pos (sub_pos.mpr hir), mul_comm (x s - x i)]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ioc.mp hi
    have hri : x r < x i := hx ⟨hL, by omega⟩ ⟨by omega, hi'.2⟩ (by omega)
    have hsi : x s < x i := hx ⟨by omega, hU⟩ ⟨by omega, hi'.2⟩ hi'.1
    rw [abs_of_neg (sub_neg.mpr hsi), abs_of_neg (sub_neg.mpr hri)]
    congr 1
    ring

/-- At physical endpoints the corresponding exterior sums are exactly empty. -/
theorem summedGapLower_Icc_endpoints (L U : ℤ) (x : ℤ → ℝ) :
    summedGapLower (Finset.Icc L U) x L U = 0 := by
  simp [summedGapLower]

/-- Removing active exterior particles only decreases nonnegative compression. -/
theorem summedGapLower_mono_active {J K : Finset ℤ} {x : ℤ → ℝ} {r s : ℤ}
    (hrs : r < s) (hsub : Finset.Icc r s ⊆ J) (hJK : J ⊆ K)
    (hx : StrictMonoOn x (↑K : Set ℤ)) :
    summedGapLower J x r s ≤ summedGapLower K x r s := by
  unfold summedGapLower
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum_of_subset_of_nonneg (by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hJK (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩)
  intro i _ _
  exact div_nonneg (sub_nonneg.mpr (hx
    (hJK (hsub (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩)))
    (hJK (hsub (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩))) hrs).le)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Continuous finite paths give continuous interior interactions. -/
theorem continuous_summedGapUpper {J : Finset ℤ} {q : Time → ℤ → ℝ} {r s : ℤ}
    (hrs : r < s) (hsub : Finset.Icc r s ⊆ J)
    (hc : ∀ i ∈ J, Continuous (fun t => q t i))
    (ho : ∀ t, StrictMonoOn (q t) (↑J : Set ℤ)) :
    Continuous (fun t => summedGapUpper (q t) r s) := by
  have hr : r ∈ J := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩)
  have hs : s ∈ J := hsub (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩)
  apply Continuous.add
  · apply Continuous.const_mul
    apply continuous_finsetSum
    intro i hi
    have hi' := Finset.mem_Ioc.mp hi
    have hiJ := hsub (Finset.mem_Icc.mpr ⟨hi'.1.le, hi'.2⟩)
    exact ((hc i hiJ).sub (hc r hr)).inv₀
      (fun t => sub_ne_zero.mpr (ne_of_gt (ho t hr hiJ hi'.1)))
  · apply Continuous.const_mul
    apply continuous_finsetSum
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hiJ := hsub (Finset.mem_Icc.mpr ⟨hi'.1, hi'.2.le⟩)
    exact ((hc s hs).sub (hc i hiJ)).inv₀
      (fun t => sub_ne_zero.mpr (ne_of_gt (ho t hiJ hs hi'.2)))

/-- Continuous finite paths give continuous exterior interactions, with no
singularity at a physical endpoint. -/
theorem continuous_summedGapLower {J : Finset ℤ} {q : Time → ℤ → ℝ} {r s : ℤ}
    (hrs : r < s) (hsub : Finset.Icc r s ⊆ J)
    (hc : ∀ i ∈ J, Continuous (fun t => q t i))
    (ho : ∀ t, StrictMonoOn (q t) (↑J : Set ℤ)) :
    Continuous (fun t => summedGapLower J (q t) r s) := by
  have hr : r ∈ J := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩)
  have hs : s ∈ J := hsub (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩)
  have hd := (continuous_finiteDrift J q hc
    (fun t i j hi hj hij => ho t hi hj hij) hs).sub
      (continuous_finiteDrift J q hc (fun t i j hi hj hij => ho t hi hj hij) hr)
  apply ((continuous_summedGapUpper hrs hsub hc ho).sub (hd.div_const 2)).congr
  intro t
  have he := finiteDrift_difference_eq_summedGapUpper_sub_lower hrs hsub (ho t)
  change summedGapUpper (q t) r s -
    (finiteDrift J (q t) s - finiteDrift J (q t) r) / 2 = summedGapLower J (q t) r s
  linarith


/-- The exact time-shifted summed-gap equation (8.38). The particle SDE
coefficient `β/2` becomes `β` because the endpoint drift difference is twice
`upper-lower`. The event is simultaneous in all active endpoints and times. -/
theorem FiniteDysonSolution.ae_summed_gap_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) :
    ∀ᵐ ω ∂P, ∀ r s : ℤ, r < s → Finset.Icc r s ⊆ J → ∀ u₀ u : Time,
      IntervalIntegrable (fun w : ℝ => summedGapUpper (fun i => X i w.toNNReal ω) r s)
        volume (u₀ : ℝ) (u : ℝ) ∧
      IntervalIntegrable (fun w : ℝ => summedGapLower J (fun i => X i w.toNNReal ω) r s)
        volume (u₀ : ℝ) (u : ℝ) ∧
      (X s u ω - X r u ω) - (X s u₀ ω - X r u₀ ω) =
        (B s u ω - B s u₀ ω) - (B r u ω - B r u₀ ω) +
        β * ∫ w in (u₀ : ℝ)..(u : ℝ),
          (summedGapUpper (fun i => X i w.toNNReal ω) r s -
            summedGapLower J (fun i => X i w.toNNReal ω) r s) := by
  filter_upwards [hX.2] with ω hω
  intro r s hrs hsub u₀ u
  have hr : r ∈ J := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩)
  have hs : s ∈ J := hsub (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩)
  let q : Time → ℤ → ℝ := fun t i => X i t ω
  have ho (t : Time) : StrictMonoOn (q t) (↑J : Set ℤ) :=
    fun i hi j hj hij => hω.2.1 t i j hi hj hij
  have huc := (continuous_summedGapUpper hrs hsub hω.1 ho).comp continuous_real_toNNReal
  have hlc := (continuous_summedGapLower hrs hsub hω.1 ho).comp continuous_real_toNNReal
  refine ⟨huc.intervalIntegrable _ _, hlc.intervalIntegrable _ _, ?_⟩
  let D : ℝ → ℝ := fun w => finiteDrift J (q w.toNNReal) s - finiteDrift J (q w.toNNReal) r
  have hDc : Continuous D :=
    ((continuous_finiteDrift J q hω.1 hω.2.1 hs).sub
      (continuous_finiteDrift J q hω.1 hω.2.1 hr)).comp continuous_real_toNNReal
  have hDint : (∫ w in (0 : ℝ)..(u : ℝ), D w) -
      (∫ w in (0 : ℝ)..(u₀ : ℝ), D w) = ∫ w in (u₀ : ℝ)..(u : ℝ), D w := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hDc.intervalIntegrable (μ := volume) 0 (u₀ : ℝ)) (hDc.intervalIntegrable (μ := volume) (u₀ : ℝ) (u : ℝ))
    linarith
  have hDforce : (∫ w in (u₀ : ℝ)..(u : ℝ), D w) =
      2 * ∫ w in (u₀ : ℝ)..(u : ℝ),
        (summedGapUpper (q w.toNNReal) r s - summedGapLower J (q w.toNNReal) r s) := by
    calc
      _ = ∫ w in (u₀ : ℝ)..(u : ℝ),
          2 * (summedGapUpper (q w.toNNReal) r s - summedGapLower J (q w.toNNReal) r s) := by
        apply intervalIntegral.integral_congr
        intro w _
        exact finiteDrift_difference_eq_summedGapUpper_sub_lower hrs hsub (ho _)
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hsubInt (v : Time) : (∫ w in (0 : ℝ)..(v : ℝ), D w) =
      (∫ w in (0 : ℝ)..(v : ℝ), finiteDrift J (q w.toNNReal) s) -
      (∫ w in (0 : ℝ)..(v : ℝ), finiteDrift J (q w.toNNReal) r) :=
    intervalIntegral.integral_sub (hω.2.2 s hs v).1 (hω.2.2 r hr v).1
  calc
    _ = (B s u ω - B s u₀ ω) - (B r u ω - B r u₀ ω) +
        β / 2 * ((∫ w in (0 : ℝ)..(u : ℝ), D w) - (∫ w in (0 : ℝ)..(u₀ : ℝ), D w)) := by
      rw [hsubInt u, hsubInt u₀, (hω.2.2 s hs u).2, (hω.2.2 r hr u).2,
        (hω.2.2 s hs u₀).2, (hω.2.2 r hr u₀).2]
      ring
    _ = _ := by rw [hDint, hDforce]; ring


/-- Deterministic buffered inequalities (8.39a,b). `Q` is the explicit
one-step upper-increment input from (8.28); no Bessel estimate is assumed
implicitly. `U,L` represent the two nonnegative interaction integrals. -/
theorem summedGap_buffer_inequalities (q₀ q Q : ℤ → ℝ) {r s : ℤ}
    (hrs : r ≤ s) (C : Finset ℤ) (hC : C ⊆ Finset.Ico r s)
    {β U L noise O : ℝ} (hβ : 0 ≤ β) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (heq : (q s - q r) - (q₀ s - q₀ r) = noise + β * (U - L))
    (hnoise : |noise| ≤ O)
    (hQ : ∀ i ∈ Finset.Ico r s \ C, realGaps q i - realGaps q₀ i ≤ Q i)
    (hpos : ∀ i ∈ Finset.Ico r s \ C, 0 ≤ realGaps q i) :
    (∑ i ∈ C, realGaps q₀ i) - β * L - O -
        (∑ i ∈ Finset.Ico r s \ C, Q i) ≤ ∑ i ∈ C, realGaps q i ∧
    (∑ i ∈ C, realGaps q i) ≤ (∑ i ∈ C, realGaps q₀ i) + β * U + O +
        (∑ i ∈ Finset.Ico r s \ C, realGaps q₀ i) := by
  have hs (v : ℤ → ℝ) :
      (∑ i ∈ C, realGaps v i) + (∑ i ∈ Finset.Ico r s \ C, realGaps v i) = v s - v r := by
    rw [add_comm, Finset.sum_sdiff hC, sum_realGaps_Ico v hrs]
  have hb : (∑ i ∈ Finset.Ico r s \ C, realGaps q i) -
      (∑ i ∈ Finset.Ico r s \ C, realGaps q₀ i) ≤
      ∑ i ∈ Finset.Ico r s \ C, Q i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hQ
  have hp : 0 ≤ ∑ i ∈ Finset.Ico r s \ C, realGaps q i := Finset.sum_nonneg hpos
  have hn := abs_le.mp hnoise
  have hβU := mul_nonneg hβ hU
  have hβL := mul_nonneg hβ hL
  constructor <;> nlinarith [hs q, hs q₀]

/-- The source buffered estimates (8.39) along an actual finite solution,
conditional only on the displayed buffer increment and noise bounds. -/
theorem FiniteDysonSolution.ae_buffered_summed_gap_inequalities
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂P, ∀ r s : ℤ, r < s → Finset.Icc r s ⊆ J →
      ∀ C : Finset ℤ, C ⊆ Finset.Ico r s → ∀ u₀ u : Time, u₀ ≤ u →
      ∀ (Q : ℤ → ℝ) (O : ℝ),
      (∀ i ∈ Finset.Ico r s \ C,
        realGaps (fun j => X j u ω) i - realGaps (fun j => X j u₀ ω) i ≤ Q i) →
      |(B s u ω - B s u₀ ω) - (B r u ω - B r u₀ ω)| ≤ O →
      (∑ i ∈ C, realGaps (fun j => X j u₀ ω) i) -
        β * (∫ w in (u₀ : ℝ)..(u : ℝ), summedGapLower J (fun i => X i w.toNNReal ω) r s) -
        O - (∑ i ∈ Finset.Ico r s \ C, Q i) ≤
          (∑ i ∈ C, realGaps (fun j => X j u ω) i) ∧
      (∑ i ∈ C, realGaps (fun j => X j u ω) i) ≤
        (∑ i ∈ C, realGaps (fun j => X j u₀ ω) i) +
        β * (∫ w in (u₀ : ℝ)..(u : ℝ), summedGapUpper (fun i => X i w.toNNReal ω) r s) +
        O + (∑ i ∈ Finset.Ico r s \ C, realGaps (fun j => X j u₀ ω) i) := by
  filter_upwards [hX.2, hX.ae_summed_gap_equation] with ω hω he
  intro r s hrs hsub C hC u₀ u hu Q O hQ hO
  obtain ⟨hUi, hLi, heq⟩ := he r s hrs hsub u₀ u
  rw [intervalIntegral.integral_sub hUi hLi] at heq
  have hnon (w : ℝ) := summedGapUpper_lower_nonneg hrs hsub
    (fun i hi j hj hij => hω.2.1 w.toNNReal i j hi hj hij)
  apply summedGap_buffer_inequalities (fun j => X j u₀ ω) (fun j => X j u ω) Q
    hrs.le C hC hβ
    (intervalIntegral.integral_nonneg_of_forall (by exact_mod_cast hu) (fun w => (hnon w).1))
    (intervalIntegral.integral_nonneg_of_forall (by exact_mod_cast hu) (fun w => (hnon w).2))
    heq hO hQ
  intro i hi
  have hi' := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1
  exact sub_nonneg.mpr (hω.2.1 u i (i + 1)
    (hsub (Finset.mem_Icc.mpr ⟨hi'.1, hi'.2.le⟩))
    (hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (by omega)).le


/-- Reflection identifies the two harmonic endpoint sums in (8.46). -/
theorem summedGap_harmonic_reflection (r s : ℤ) :
    (∑ i ∈ Finset.Ico r s, ((s - i : ℤ) : ℝ)⁻¹) =
      ∑ i ∈ Finset.Ioc r s, ((i - r : ℤ) : ℝ)⁻¹ := by
  apply Finset.sum_bij (fun i _ => r + s - i)
  · intro i hi
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at hi ⊢
    omega
  · intro i hi j hj he
    omega
  · intro j hj
    refine ⟨r + s - j, ?_, by omega⟩
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢
    omega
  · intro i _
    congr 2
    omega

/-- The exact harmonic upper interaction bound (8.46), under the two source
inward directed-average inequalities. The right side is `c⁻¹ H_(s-r)`. -/
theorem summedGapUpper_le_harmonic {x : ℤ → ℝ} {r s : ℤ} {c : ℝ}
    (hc : 0 < c)
    (hleft : ∀ i ∈ Finset.Ioc r s, c * ((i - r : ℤ) : ℝ) ≤ x i - x r)
    (hright : ∀ i ∈ Finset.Ico r s, c * ((s - i : ℤ) : ℝ) ≤ x s - x i) :
    summedGapUpper x r s ≤ c⁻¹ * ∑ i ∈ Finset.Ioc r s, ((i - r : ℤ) : ℝ)⁻¹ := by
  have hfirst : (∑ i ∈ Finset.Ioc r s, (x i - x r)⁻¹) ≤
      c⁻¹ * ∑ i ∈ Finset.Ioc r s, ((i - r : ℤ) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hn : (0 : ℝ) < ((i - r : ℤ) : ℝ) := by
      exact_mod_cast (sub_pos.mpr (Finset.mem_Ioc.mp hi).1)
    have hden := hleft i hi
    have hpos := mul_pos hc hn
    simpa only [mul_inv_rev, mul_comm] using (inv_le_inv₀ (hpos.trans_le hden) hpos).mpr hden
  have hsecond : (∑ i ∈ Finset.Ico r s, (x s - x i)⁻¹) ≤
      c⁻¹ * ∑ i ∈ Finset.Ico r s, ((s - i : ℤ) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hn : (0 : ℝ) < ((s - i : ℤ) : ℝ) := by
      exact_mod_cast (sub_pos.mpr (Finset.mem_Ico.mp hi).2)
    have hden := hright i hi
    have hpos := mul_pos hc hn
    simpa only [mul_inv_rev, mul_comm] using (inv_le_inv₀ (hpos.trans_le hden) hpos).mpr hden
  rw [summedGap_harmonic_reflection] at hsecond
  unfold summedGapUpper
  linarith

/-- First inequality of the outward interaction estimate (8.48), retaining
the actual finite physical endpoints. Only the source outward average bounds
are assumed; the missing physical-side terms are automatically absent. -/
theorem summedGapLower_le_finite_model {L U r s : ℤ} {x : ℤ → ℝ} {c : ℝ}
    (hL : L ≤ r) (hrs : r < s) (hU : s ≤ U)
    (hx : StrictMonoOn x (Set.Icc L U)) (hc : 0 < c)
    (hleft : ∀ i ∈ Finset.Ico L r, c * ((r - i : ℤ) : ℝ) ≤ x r - x i)
    (hright : ∀ i ∈ Finset.Ioc s U, c * ((i - s : ℤ) : ℝ) ≤ x i - x s) :
    summedGapLower (Finset.Icc L U) x r s ≤
      1 / 2 * ∑ i ∈ Finset.Ico L r,
        (x s - x r) / ((c * ((r - i : ℤ) : ℝ)) * ((x s - x r) + c * ((r - i : ℤ) : ℝ))) +
      1 / 2 * ∑ i ∈ Finset.Ioc s U,
        (x s - x r) / (((x s - x r) + c * ((i - s : ℤ) : ℝ)) * (c * ((i - s : ℤ) : ℝ))) := by
  have hZ : 0 < x s - x r := sub_pos.mpr (hx ⟨hL, by omega⟩ ⟨by omega, hU⟩ hrs)
  rw [summedGapLower_Icc_eq_sides hL hrs hU hx]
  apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (by norm_num)
  · apply Finset.sum_le_sum
    intro i hi
    have hn : (0 : ℝ) < ((r - i : ℤ) : ℝ) := by
      exact_mod_cast (sub_pos.mpr (Finset.mem_Ico.mp hi).2)
    have hd := hleft i hi
    have hdpos := mul_pos hc hn
    have his : (x s - x r) + c * ((r - i : ℤ) : ℝ) ≤ x s - x i := by linarith
    apply div_le_div₀ hZ.le (le_refl _) (mul_pos hdpos (by positivity))
    exact mul_le_mul hd his (by positivity) (hdpos.trans_le hd).le
  · apply Finset.sum_le_sum
    intro i hi
    have hn : (0 : ℝ) < ((i - s : ℤ) : ℝ) := by
      exact_mod_cast (sub_pos.mpr (Finset.mem_Ioc.mp hi).1)
    have hd := hright i hi
    have hdpos := mul_pos hc hn
    have hir : (x s - x r) + c * ((i - s : ℤ) : ℝ) ≤ x i - x r := by linarith
    apply div_le_div₀ hZ.le (le_refl _) (mul_pos (by positivity) hdpos)
    exact mul_le_mul hir hd hdpos.le (by linarith)


/-- The integer-label harmonic sum is exactly the source's `H_(s-r)`. -/
theorem summedGap_harmonic_eq (r s : ℤ) (hrs : r ≤ s) :
    (∑ i ∈ Finset.Ioc r s, ((i - r : ℤ) : ℝ)⁻¹) =
      (harmonic (s - r).toNat : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  symm
  apply Finset.sum_bij (fun n _ => r + ((n + 1 : ℕ) : ℤ))
  · intro n hn
    simp only [Finset.mem_range, Finset.mem_Ioc] at hn ⊢
    omega
  · intro n hn m hm he
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    refine ⟨(i - r - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro n _
    congr 1
    push_cast
    ring

/-- The logarithmic version of the inward interaction estimate (8.46). -/
theorem summedGapUpper_le_log {x : ℤ → ℝ} {r s : ℤ} {c : ℝ}
    (hrs : r ≤ s) (hc : 0 < c)
    (hleft : ∀ i ∈ Finset.Ioc r s, c * ((i - r : ℤ) : ℝ) ≤ x i - x r)
    (hright : ∀ i ∈ Finset.Ico r s, c * ((s - i : ℤ) : ℝ) ≤ x s - x i) :
    summedGapUpper x r s ≤ c⁻¹ * (1 + Real.log ((s - r : ℤ) : ℝ)) := by
  have hsum := summedGapUpper_le_harmonic hc hleft hright
  rw [summedGap_harmonic_eq r s hrs] at hsum
  apply hsum.trans
  have hlog := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (s - r).toNat) (inv_nonneg.mpr hc.le)
  have hcast : ((s - r).toNat : ℝ) = ((s - r : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hrs)
  simpa only [hcast] using hlog


/-- The elementary finite logarithmic estimate used in (8.48), proved by
comparison with the integral of `a/(x(x+a))`. -/
theorem sum_gapCompression_model_le_log {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (∑ k ∈ Finset.range n, a / (((k : ℝ) + 1) * ((k : ℝ) + 1 + a))) ≤
      1 + Real.log (1 + a) := by
  let f : ℝ → ℝ := fun x => a / (x * (x + a))
  have hlog : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  cases n with
  | zero => simpa using (show (0 : ℝ) ≤ 1 + Real.log (1 + a) by linarith)
  | succ n =>
    have hanti : AntitoneOn f (Icc 1 (1 + (n : ℝ))) := by
      intro x hx y hy hxy
      have hxpos : 0 < x := by linarith [hx.1]
      have hxapos : 0 < x + a := by positivity
      have hypos : 0 < y := by linarith [hy.1]
      apply div_le_div₀ ha (le_refl _) (mul_pos hxpos hxapos)
      have hxa : x + a ≤ y + a := by linarith
      exact mul_le_mul hxy hxa hxapos.le hypos.le
    have hfc : ContinuousOn f (Icc 1 (1 + (n : ℝ))) := by
      apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.add continuousOn_const))
      intro x hx
      have hxpos : 0 < x := by linarith [hx.1]
      exact (mul_pos hxpos (by positivity : 0 < x + a)).ne'
    have hfi : IntervalIntegrable f volume 1 (1 + (n : ℝ)) :=
      hfc.intervalIntegrable_of_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hint : (∫ x in (1 : ℝ)..(1 + (n : ℝ)), f x) =
        (Real.log (1 + (n : ℝ)) - Real.log (1 + (n : ℝ) + a)) + Real.log (1 + a) := by
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => Real.log x - Real.log (x + a)) (f' := f) (fun x hx => ?_) hfi
      · simpa only [Real.log_one, zero_sub, sub_neg_eq_add] using he
      · rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ 1 + (n : ℝ))] at hx
        have hxpos : 0 < x := by linarith [hx.1]
        have hxapos : 0 < x + a := by positivity
        convert (Real.hasDerivAt_log hxpos.ne').sub
          (((hasDerivAt_id x).add_const a).log hxapos.ne') using 1
        · funext y
          rfl
        · dsimp [f, id]
          field_simp
          ring
    have htail := hanti.sum_le_integral
    have hlogs : Real.log (1 + (n : ℝ)) ≤ Real.log (1 + (n : ℝ) + a) :=
      Real.log_le_log (by positivity) (by linarith)
    have hf0 : f 1 ≤ 1 := by
      dsimp [f]
      rw [one_mul]
      exact (div_le_one (by positivity : 0 < (1 : ℝ) + a)).mpr (by linarith)
    rw [Finset.sum_range_succ']
    have htail' : (∑ k ∈ Finset.range n,
        a / (((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 1 + a)) ≤
        ∫ x in (1 : ℝ)..(1 + (n : ℝ)), f x := by
      convert htail using 1
      apply Finset.sum_congr rfl
      intro k _
      dsimp [f]
      push_cast
      rw [div_div]
      congr 2 <;> ring
    have htail'' : (∑ k ∈ Finset.range n,
        a / ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1 + a))) ≤
        ∫ x in (1 : ℝ)..(1 + (n : ℝ)), f x := by
      simpa only [div_div] using htail'
    have hzero : a / (((0 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 1 + a) ≤ 1 := by
      simpa [f] using hf0
    simp only [Nat.cast_zero, zero_add, one_mul]
    rw [hint] at htail''
    dsimp [f] at hf0
    simp only [one_mul] at hf0
    linarith


/-- Reindex a finite left exterior by its positive distance from the endpoint. -/
theorem sum_Ico_left_distances (F : ℤ → ℝ) {L r : ℤ} (hL : L ≤ r) :
    (∑ i ∈ Finset.Ico L r, F (r - i)) =
      ∑ n ∈ Finset.range (r - L).toNat, F ((n + 1 : ℕ) : ℤ) := by
  symm
  apply Finset.sum_bij (fun n _ => r - ((n + 1 : ℕ) : ℤ))
  · intro n hn
    simp only [Finset.mem_range, Finset.mem_Ico] at hn ⊢
    omega
  · intro n hn m hm he
    omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    refine ⟨(r - i - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro n _
    congr 1
    omega

/-- Reindex a finite right exterior by its positive distance from the endpoint. -/
theorem sum_Ioc_right_distances (F : ℤ → ℝ) {s U : ℤ} (hU : s ≤ U) :
    (∑ i ∈ Finset.Ioc s U, F (i - s)) =
      ∑ n ∈ Finset.range (U - s).toNat, F ((n + 1 : ℕ) : ℤ) := by
  symm
  apply Finset.sum_bij (fun n _ => s + ((n + 1 : ℕ) : ℤ))
  · intro n hn
    simp only [Finset.mem_range, Finset.mem_Ioc] at hn ⊢
    omega
  · intro n hn m hm he
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    refine ⟨(i - s - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro n _
    congr 1
    omega

/-- Rescaling the finite rational model preserves the exact source constant. -/
theorem sum_scaled_gapCompression_model_le_log {Z c : ℝ}
    (hZ : 0 ≤ Z) (hc : 0 < c) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      Z / ((c * ((k : ℝ) + 1)) * (Z + c * ((k : ℝ) + 1)))) ≤
      c⁻¹ * (1 + Real.log (1 + Z / c)) := by
  have hsum := mul_le_mul_of_nonneg_left
    (sum_gapCompression_model_le_log (div_nonneg hZ hc.le) n) (inv_nonneg.mpr hc.le)
  apply le_trans _ hsum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  apply le_of_eq
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden : 0 < Z + c * ((k : ℝ) + 1) := by positivity
  have hden' : 0 < (k : ℝ) + 1 + Z / c := by positivity
  field_simp
  ring

/-- The endpoint-independent logarithmic exterior bound (8.48). Finite
physical endpoints are retained throughout; no exterior particle is added. -/
theorem summedGapLower_le_log {L U r s : ℤ} {x : ℤ → ℝ} {c : ℝ}
    (hL : L ≤ r) (hrs : r < s) (hU : s ≤ U)
    (hx : StrictMonoOn x (Set.Icc L U)) (hc : 0 < c)
    (hleft : ∀ i ∈ Finset.Ico L r, c * ((r - i : ℤ) : ℝ) ≤ x r - x i)
    (hright : ∀ i ∈ Finset.Ioc s U, c * ((i - s : ℤ) : ℝ) ≤ x i - x s) :
    summedGapLower (Finset.Icc L U) x r s ≤
      c⁻¹ * (1 + Real.log (1 + (x s - x r) / c)) := by
  let Z := x s - x r
  have hZ : 0 ≤ Z := (sub_pos.mpr (hx ⟨hL, by omega⟩ ⟨by omega, hU⟩ hrs)).le
  have hb := summedGapLower_le_finite_model hL hrs hU hx hc hleft hright
  have hleft' : (∑ i ∈ Finset.Ico L r,
      Z / ((c * ((r - i : ℤ) : ℝ)) * (Z + c * ((r - i : ℤ) : ℝ)))) ≤
      c⁻¹ * (1 + Real.log (1 + Z / c)) := by
    rw [sum_Ico_left_distances (fun j : ℤ => Z / ((c * (j : ℝ)) * (Z + c * (j : ℝ)))) hL]
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] using
      sum_scaled_gapCompression_model_le_log hZ hc (r - L).toNat
  have hright' : (∑ i ∈ Finset.Ioc s U,
      Z / ((Z + c * ((i - s : ℤ) : ℝ)) * (c * ((i - s : ℤ) : ℝ)))) ≤
      c⁻¹ * (1 + Real.log (1 + Z / c)) := by
    simp_rw [mul_comm (Z + c * _) (c * _)]
    rw [sum_Ioc_right_distances (fun j : ℤ => Z / ((c * (j : ℝ)) * (Z + c * (j : ℝ)))) hU]
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] using
      sum_scaled_gapCompression_model_le_log hZ hc (U - s).toNat
  change summedGapLower (Finset.Icc L U) x r s ≤ _
  change summedGapLower (Finset.Icc L U) x r s ≤ 1 / 2 * _ + 1 / 2 * _ at hb
  linarith


/-- The source oscillation `O_(r,s)(u₀,u₁)`, using its actual compact time
suprema. It is defined for all paths and endpoints. -/
def summedGapNoiseOscillation (b : ℤ → Time → ℝ) (r s : ℤ) (u₀ u₁ : Time) : ℝ :=
  sSup ((fun w => |b r w - b r u₀|) '' Icc u₀ u₁) +
    sSup ((fun w => |b s w - b s u₀|) '' Icc u₀ u₁)

/-- Continuous driver paths give precisely the source oscillation bound. -/
theorem abs_summed_gap_noise_le_oscillation {b : ℤ → Time → ℝ} {r s : ℤ}
    (hr : Continuous (b r)) (hs : Continuous (b s)) {u₀ u₁ u : Time}
    (hu : u ∈ Icc u₀ u₁) :
    |(b s u - b s u₀) - (b r u - b r u₀)| ≤
      summedGapNoiseOscillation b r s u₀ u₁ := by
  have hrc : BddAbove ((fun w => |b r w - b r u₀|) '' Icc u₀ u₁) :=
    (isCompact_Icc.image ((hr.sub (continuous_const (y := b r u₀))).abs)).bddAbove
  have hsc : BddAbove ((fun w => |b s w - b s u₀|) '' Icc u₀ u₁) :=
    (isCompact_Icc.image ((hs.sub (continuous_const (y := b s u₀))).abs)).bddAbove
  have hrle := le_csSup hrc (mem_image_of_mem (fun w => |b r w - b r u₀|) hu)
  have hsle := le_csSup hsc (mem_image_of_mem (fun w => |b s w - b s u₀|) hu)
  calc
    _ = |(b s u - b s u₀) + -(b r u - b r u₀)| := by rw [sub_eq_add_neg]
    _ ≤ |b s u - b s u₀| + |-(b r u - b r u₀)| := abs_add_le _ _
    _ = |b r u - b r u₀| + |b s u - b s u₀| := by rw [abs_neg, add_comm]
    _ ≤ _ := add_le_add hrle hsle

/-- Source (8.39) with the literal compact-prefix driver oscillation. The
only remaining buffer premise is the displayed Bessel upper increment bound. -/
theorem FiniteDysonSolution.ae_buffered_summed_gap_oscillation_inequalities
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) (hB : BrownianFamily P F B) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂P, ∀ r s : ℤ, r < s → Finset.Icc r s ⊆ J →
      ∀ C : Finset ℤ, C ⊆ Finset.Ico r s → ∀ u₀ u₁ u : Time, u ∈ Icc u₀ u₁ →
      ∀ Q : ℤ → ℝ,
      (∀ i ∈ Finset.Ico r s \ C,
        realGaps (fun j => X j u ω) i - realGaps (fun j => X j u₀ ω) i ≤ Q i) →
      (∑ i ∈ C, realGaps (fun j => X j u₀ ω) i) -
        β * (∫ w in (u₀ : ℝ)..(u : ℝ), summedGapLower J (fun i => X i w.toNNReal ω) r s) -
        summedGapNoiseOscillation (fun i t => B i t ω) r s u₀ u₁ -
        (∑ i ∈ Finset.Ico r s \ C, Q i) ≤ (∑ i ∈ C, realGaps (fun j => X j u ω) i) ∧
      (∑ i ∈ C, realGaps (fun j => X j u ω) i) ≤
        (∑ i ∈ C, realGaps (fun j => X j u₀ ω) i) +
        β * (∫ w in (u₀ : ℝ)..(u : ℝ), summedGapUpper (fun i => X i w.toNNReal ω) r s) +
        summedGapNoiseOscillation (fun i t => B i t ω) r s u₀ u₁ +
        (∑ i ∈ Finset.Ico r s \ C, realGaps (fun j => X j u₀ ω) i) := by
  have hb := ae_all_iff.mpr fun i => (hB.1 i).1.cont
  filter_upwards [hX.ae_buffered_summed_gap_inequalities hβ, hb] with ω hω hbc
  intro r s hrs hsub C hC u₀ u₁ u hu Q hQ
  exact hω r s hrs hsub C hC u₀ u hu.1 Q _ hQ
    (abs_summed_gap_noise_le_oscillation (b := fun i t => B i t ω)
      (r := r) (s := s) (hbc r) (hbc s) hu)


/-- Literal bridge from particle differences to the cumulative adjacent-gap
notation `z_(a,b)` used in source (8.36). -/
theorem summedGapUpper_eq_cumulativeGapSums (x : ℤ → ℝ) (r s : ℤ) :
    summedGapUpper x r s =
      1 / 2 * ∑ i ∈ Finset.Ioc r s, (∑ j ∈ Finset.Ico r i, realGaps x j)⁻¹ +
      1 / 2 * ∑ i ∈ Finset.Ico r s, (∑ j ∈ Finset.Ico i s, realGaps x j)⁻¹ := by
  unfold summedGapUpper
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [sum_realGaps_Ico x (Finset.mem_Ioc.mp hi).1.le]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [sum_realGaps_Ico x (Finset.mem_Ico.mp hi).2.le]

/-- Literal cumulative-gap bridge for source (8.37), including physical
endpoints and its empty-sum convention. -/
theorem summedGapLower_eq_cumulativeGapSums {L U r s : ℤ} {x : ℤ → ℝ}
    (hL : L ≤ r) (hrs : r < s) (hU : s ≤ U)
    (hx : StrictMonoOn x (Set.Icc L U)) :
    summedGapLower (Finset.Icc L U) x r s =
      1 / 2 * ∑ i ∈ Finset.Ico L r,
        (∑ j ∈ Finset.Ico r s, realGaps x j) /
          ((∑ j ∈ Finset.Ico i r, realGaps x j) * (∑ j ∈ Finset.Ico i s, realGaps x j)) +
      1 / 2 * ∑ i ∈ Finset.Ioc s U,
        (∑ j ∈ Finset.Ico r s, realGaps x j) /
          ((∑ j ∈ Finset.Ico r i, realGaps x j) * (∑ j ∈ Finset.Ico s i, realGaps x j)) := by
  rw [summedGapLower_Icc_eq_sides hL hrs hU hx]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    rw [sum_realGaps_Ico x hrs.le, sum_realGaps_Ico x hi'.2.le,
      sum_realGaps_Ico x (by omega : i ≤ s)]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ioc.mp hi
    rw [sum_realGaps_Ico x hrs.le, sum_realGaps_Ico x (by omega : r ≤ i),
      sum_realGaps_Ico x hi'.1.le]


/-- Literal finite-sum version of (8.38), via the checked cumulative-gap
identity rather than an identification left to the consumer. -/
theorem FiniteDysonSolution.ae_cumulative_gap_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) :
    ∀ᵐ ω ∂P, ∀ r s : ℤ, r < s → Finset.Icc r s ⊆ J → ∀ u₀ u : Time,
      (∑ i ∈ Finset.Ico r s, realGaps (fun j => X j u ω) i) -
        (∑ i ∈ Finset.Ico r s, realGaps (fun j => X j u₀ ω) i) =
      (B s u ω - B s u₀ ω) - (B r u ω - B r u₀ ω) +
      β * ∫ w in (u₀ : ℝ)..(u : ℝ),
        (summedGapUpper (fun i => X i w.toNNReal ω) r s -
          summedGapLower J (fun i => X i w.toNNReal ω) r s) := by
  filter_upwards [hX.ae_summed_gap_equation] with ω hω
  intro r s hrs hsub u₀ u
  rw [sum_realGaps_Ico _ hrs.le, sum_realGaps_Ico _ hrs.le]
  exact (hω r s hrs hsub u₀ u).2.2

end
end InfiniteDyson
