module

public import InfiniteDyson.RelaxationSymmetricProductCutoff
public import InfiniteDyson.RelaxationPhaseIdentification

/-! The symmetric paired canonical product and its exact logarithmic phase. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace InfiniteDyson

/-- The entire paired product appearing in source (7.2). -/
def symmetricPairedProduct (a : ℕ → ℝ) (ε : Bool) (z : ℂ) : ℂ :=
  z ^ (if ε then 1 else 0) * ∏' j, (1 - z ^ 2 / (a (j + 1) : ℂ) ^ 2)

private theorem genusFactor_mul_neg (z : ℂ) :
    genusFactor z * genusFactor (-z) = 1 - z ^ 2 := by
  unfold genusFactor
  calc
    _ = (Complex.exp z * Complex.exp (-z)) * ((1 - z) * (1 + z)) := by ring
    _ = 1 - z ^ 2 := by rw [← Complex.exp_add]; simp; ring

/-- Pairing the two genus-one tails cancels their exponential corrections. -/
theorem symmetricNaturalParameter_canonical {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (hs : Summable (fun j : ℕ => (a (j + 1))⁻¹ ^ 2)) (ε : Bool)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < a 1) (z : ℂ) :
    (symmetricNaturalParameter ha hs ε hb hb₁).canonical z = symmetricPairedProduct a ε z := by
  have hp := (genusOneProduct_hasProdLocallyUniformlyOn hs).hasProd (mem_univ z)
  have hn := (genusOneProduct_hasProdLocallyUniformlyOn hs).hasProd (mem_univ (-z))
  have hpair : (∏' j, genusFactor (z * (((a (j + 1))⁻¹ : ℝ) : ℂ))) *
      (∏' j, genusFactor (-z * (((a (j + 1))⁻¹ : ℝ) : ℂ))) =
      ∏' j, (1 - z ^ 2 / (a (j + 1) : ℂ) ^ 2) := by
    have h := (hp.mul hn).tprod_eq.symm
    change _ = _ at h
    calc
      _ = ∏' j, genusFactor (z * (((a (j + 1))⁻¹ : ℝ) : ℂ)) *
          genusFactor (-z * (((a (j + 1))⁻¹ : ℝ) : ℂ)) := by simpa only [genusOneProduct] using h
      _ = _ := tprod_congr fun j => by
        rw [show -z * (((a (j + 1))⁻¹ : ℝ) : ℂ) = -(z * (((a (j + 1))⁻¹ : ℝ) : ℂ)) by ring,
          genusFactor_mul_neg]
        simp only [mul_pow, Complex.ofReal_inv, inv_pow, div_eq_mul_inv]
  have hindices (k : ℕ) : (centralInnerRoots b hb k).indices = ∅ := by
    ext j
    simp [InnerRoots.indices, centralInnerRoots]
  have hiP : (symmetricNaturalParameter ha hs ε hb hb₁).posInner.indices = ∅ := hindices _
  have hiN : (symmetricNaturalParameter ha hs ε hb hb₁).negInner.indices = ∅ := hindices _
  rw [ExtendedInitial.canonical, symmetricNaturalParameter_gamma2, hiP, hiN]
  simp only [Finset.prod_empty, symmetricNaturalParameter, symmetricReciprocalTail,
    centralInnerRoots, Nat.add_zero, Complex.ofReal_zero, neg_zero, zero_mul, sub_zero,
    zero_div, Complex.exp_zero, one_mul, mul_one]
  rw [mul_assoc, hpair]
  rfl

/-- The explicit symmetric parameter is natural at every cutoff before its
first positive root. -/
theorem symmetricNaturalParameter_naturalData {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (hs : Summable (fun j : ℕ => (a (j + 1))⁻¹ ^ 2)) (ε : Bool)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < a 1) (ξ : Configuration)
    (hξ : ξ.mass = symmetricRootMeasure ε a) :
    NaturalData ξ (symmetricNaturalParameter ha hs ε hb hb₁) := by
  let v := symmetricNaturalParameter ha hs ε hb hb₁
  have hv : v.rootMeasure = ξ.mass :=
    (symmetricNaturalParameter_rootMeasure ha hs ε hb hb₁).trans hξ.symm
  have hC : v.rootConfiguration = ξ := Configuration.ext_mass (v.rootConfiguration_mass.trans hv)
  have hsym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass := by
    rw [hξ, symmetricRootMeasure_map_neg]
  refine ⟨?_, ?_, ⟨hv, rfl, symmetricNaturalParameter_gamma2 _ _ _ _ _⟩, ?_⟩
  · rw [← hC]
    exact v.rootConfiguration_cutoff hb
  · rw [← hC]
    exact v.squareTail_rootConfiguration_lt_top hb
  · change Tendsto (reciprocalPartial ξ b) atTop (𝓝 (0 : ℝ))
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr
      (fun R => (reciprocalPartial_eq_zero_of_symmetric ξ hsym b R).symm)

/-- Source (7.2) for every natural encoding, up to a nonzero constant
independent of the spectral argument. The identity includes the real zeros. -/
theorem PowerCounting.canonical_eq_const_mul_symmetricPairedProduct
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ z : ℂ, v.canonical z = C * symmetricPairedProduct a ε z := by
  have ha₁ := h.1.1 1 le_rfl
  have hb₀ : 0 < a 1 / 2 := half_pos ha₁
  have hb₁ : a 1 / 2 < a 1 := half_lt_self ha₁
  let s := symmetricNaturalParameter h.1 h.summable_inv_square_positiveRoots ε hb₀ hb₁
  have hs : NaturalData ξ s := symmetricNaturalParameter_naturalData h.1
    h.summable_inv_square_positiveRoots ε hb₀ hb₁ ξ hξ
  have hI : Complex.I.im ≠ 0 := by simp
  have hP : symmetricPairedProduct a ε Complex.I ≠ 0 := by
    rw [← symmetricNaturalParameter_canonical h.1 h.summable_inv_square_positiveRoots ε hb₀ hb₁]
    exact s.canonical_ne_zero_of_im_ne_zero hI
  refine ⟨v.canonical Complex.I / symmetricPairedProduct a ε Complex.I,
    div_ne_zero (v.canonical_ne_zero_of_im_ne_zero hI) hP, ?_⟩
  intro z
  have he := hv.canonical_ratio_eq hs hI z
  change v.canonical z / v.canonical Complex.I = s.canonical z / s.canonical Complex.I at he
  dsimp only [s] at he
  rw [symmetricNaturalParameter_canonical, symmetricNaturalParameter_canonical] at he
  field_simp [v.canonical_ne_zero_of_im_ne_zero hI, hP] at he ⊢
  exact he

/-- Exponentiating the actual finite logarithmic phase recovers the scaled
paired product. All logarithms here are the principal logarithms. -/
theorem PowerCounting.exp_criticalIndex_mul_relaxationLogPart
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {T : ℝ} (hn : criticalIndex a T ≠ 0) (hL : 0 < relaxationLength a T)
    {z : ℂ} (hz : z.im ≠ 0) :
    Complex.exp ((criticalIndex a T : ℂ) * relaxationLogPart a ε T z) =
      symmetricPairedProduct (fun j => a j / relaxationLength a T) ε z := by
  have hnC : (criticalIndex a T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : (criticalIndex a T : ℂ) * relaxationLogPart a ε T z =
      (if ε then (1 : ℂ) else 0) * Complex.log z +
        reciprocalRootLogSeries (fun j => a (j + 1) / relaxationLength a T) z := by
    unfold relaxationLogPart relaxationLogPhase
    field_simp
    ring
  rw [he, Complex.exp_add]
  have hprod := Complex.cexp_tsum_eq_tprod
    (fun j => Complex.slitPlane_ne_zero (rootLogArgument_mem_slitPlane hz
      (div_pos (h.1.1 _ (Nat.succ_pos j)) hL)))
    (summable_reciprocalRootLogSeries (h.summable_inverseSquare_rescaledRoots T) z)
  rw [reciprocalRootLogSeries, hprod]
  have hz0 : z ≠ 0 := by intro he; exact hz (he ▸ Complex.zero_im)
  cases ε <;> simp [symmetricPairedProduct, Complex.exp_log hz0]

/-- Scaling contributes only the central-root scalar from source (7.13). -/
theorem symmetricPairedProduct_scale {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (ε : Bool) {L : ℝ} (hL : L ≠ 0) (z : ℂ) :
    symmetricPairedProduct a ε ((L : ℂ) * z) =
      (L : ℂ) ^ (if ε then 1 else 0) *
        symmetricPairedProduct (fun j => a j / L) ε z := by
  unfold symmetricPairedProduct
  rw [mul_pow, mul_assoc]
  congr 1
  congr 1
  apply tprod_congr
  intro j
  have haC : (a (j + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.1 _ (Nat.succ_pos j)).ne'
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  push_cast
  field_simp

/-- Exact source (7.13), including the omitted constant `L^ε`. -/
theorem PowerCounting.symmetricNaturalParameter_canonical_scaled
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < a 1)
    {T : ℝ} (hn : criticalIndex a T ≠ 0) (hL : 0 < relaxationLength a T)
    {z : ℂ} (hz : z.im ≠ 0) :
    (symmetricNaturalParameter h.1 h.summable_inv_square_positiveRoots ε hb hb₁).canonical
        ((relaxationLength a T : ℂ) * z) =
      (relaxationLength a T : ℂ) ^ (if ε then 1 else 0) *
        Complex.exp ((criticalIndex a T : ℂ) * relaxationLogPart a ε T z) := by
  rw [symmetricNaturalParameter_canonical, symmetricPairedProduct_scale h.1 ε hL.ne',
    h.exp_criticalIndex_mul_relaxationLogPart ε hn hL hz]

/-- The canonical quotient for any natural encoding of the source symmetric
configuration is exactly the exponential phase quotient in (7.30). -/
theorem PowerCounting.canonical_ratio_eq_exp_relaxationLogPart
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a)
    {T : ℝ} (hn : criticalIndex a T ≠ 0) (hL : 0 < relaxationLength a T)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    v.canonical ((relaxationLength a T : ℂ) * w) /
        v.canonical ((relaxationLength a T : ℂ) * z) =
      Complex.exp ((criticalIndex a T : ℂ) *
        (relaxationLogPart a ε T w - relaxationLogPart a ε T z)) := by
  have ha₁ := h.1.1 1 le_rfl
  have hb₀ : 0 < a 1 / 2 := half_pos ha₁
  have hb₁ : a 1 / 2 < a 1 := half_lt_self ha₁
  have hs := symmetricNaturalParameter_naturalData h.1 h.summable_inv_square_positiveRoots
    ε hb₀ hb₁ ξ hξ
  have hLz : ((relaxationLength a T : ℂ) * z).im ≠ 0 := by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mul_ne_zero hL.ne' hz
  rw [hv.canonical_ratio_eq hs hLz,
    h.symmetricNaturalParameter_canonical_scaled ε hb₀ hb₁ hn hL hw,
    h.symmetricNaturalParameter_canonical_scaled ε hb₀ hb₁ hn hL hz]
  have hC : (relaxationLength a T : ℂ) ^ (if ε then 1 else 0) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  rw [mul_div_mul_left _ _ hC, ← Complex.exp_sub]
  congr 1
  ring

/-- The exact quotient identity is valid eventually, simultaneously at all
off-real numerator and denominator arguments. -/
theorem PowerCounting.eventually_canonical_ratio_eq_exp_relaxationLogPart
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) :
    ∀ᶠ T in atTop, ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 →
      v.canonical ((relaxationLength a T : ℂ) * w) /
          v.canonical ((relaxationLength a T : ℂ) * z) =
        Complex.exp ((criticalIndex a T : ℂ) *
          (relaxationLogPart a ε T w - relaxationLogPart a ε T z)) := by
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT z w hz hw
  exact h.canonical_ratio_eq_exp_relaxationLogPart ε hv hξ
    (by omega) ((h.1.1 _ hT.2.1).trans_le hT.2.2.1) hz hw

/-- The single point where the imaginary numerator meets the real axis is
null for any atomless contour parameter measure. -/
theorem PowerCounting.eventually_ae_imaginary_canonical_ratio_eq_exp_relaxationLogPart
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a)
    (ν : Measure ℝ) [NullSingletonClass ν] :
    ∀ᶠ T in atTop, ∀ z : ℂ, z.im ≠ 0 → ∀ᵐ r : ℝ ∂ν,
      v.canonical ((relaxationLength a T : ℂ) * (Complex.I * (r : ℂ))) /
          v.canonical ((relaxationLength a T : ℂ) * z) =
        Complex.exp ((criticalIndex a T : ℂ) *
          (relaxationLogPart a ε T (Complex.I * (r : ℂ)) - relaxationLogPart a ε T z)) := by
  filter_upwards [h.eventually_canonical_ratio_eq_exp_relaxationLogPart ε hv hξ] with T hT z hz
  have hr : ∀ᵐ r : ℝ ∂ν, r ≠ 0 := by simp [ae_iff]
  filter_upwards [hr] with r hr
  exact hT z (Complex.I * (r : ℂ)) hz (by simpa using hr)

end InfiniteDyson
