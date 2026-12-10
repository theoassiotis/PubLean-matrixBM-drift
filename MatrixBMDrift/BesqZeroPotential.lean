module

public import MatrixBMDrift.BesqSemigroup
import MatrixBMDrift.BesselBoundaries
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

/-- The density-at-zero probe, with its time powers normalized away from
the singular boundary time. -/
noncomputable def besqZeroProbe (ν s x : ℝ) : ℝ :=
  Real.exp ((-ν - 1) * Real.log s) * Real.exp (-x / (2 * s))

theorem besqZeroProbe_eq {ν s x : ℝ} (hs : 0 < s) :
    besqZeroProbe ν s x = s ^ (-ν - 1) * Real.exp (-x / (2 * s)) := by
  rw [besqZeroProbe, Real.rpow_def_of_pos hs, mul_comm (Real.log s)]

theorem lintegral_besqTransition_besqZeroProbe {ν x s : ℝ} (hν : 0 ≤ ν)
    (hx : 0 ≤ x) (hs : 0 < s) (t : Time) (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal (besqZeroProbe ν s y) ∂besqTransition ν t x) =
      ENNReal.ofReal (besqZeroProbe ν (s + (t : ℝ)) x) := by
  have hs' : 0 < s + (t : ℝ) := by positivity
  let u := (2 * s)⁻¹
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  let A := 1 + 2 * (t : ℝ) * u
  have hA : 0 < A := by dsimp only [A]; positivity
  have hprod : s * A = s + (t : ℝ) := by
    dsimp only [A, u]
    field_simp [hs.ne']
  have hcoeff : x * u / A = x / (2 * (s + (t : ℝ))) := by
    rw [← hprod]
    dsimp only [u]
    field_simp [hs.ne', hA.ne']
  have hcoeff' : -x * u / A = -x / (2 * (s + (t : ℝ))) := by
    simpa only [neg_mul, neg_div] using congrArg Neg.neg hcoeff
  have hneg (y : ℝ) : -y / (2 * s) = -u * y := by dsimp only [u]; ring
  simp_rw [besqZeroProbe_eq hs, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), hneg]
  change (∫⁻ y, ENNReal.ofReal (s ^ (-ν - 1)) * ENNReal.ofReal (Real.exp (-u * y))
    ∂besqTransition ν t x) = _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_besqTransition_laplace hν hx hu t ht, besqZeroProbe_eq hs',
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
  congr 1
  change s ^ (-ν - 1) * (A ^ (-ν - 1) * Real.exp (-x * u / A)) = _
  rw [← mul_assoc, ← Real.mul_rpow hs.le hA.le, hprod, hcoeff']

/-- A time-integrated exponentially discounted probe for the zero boundary. -/
noncomputable def besqZeroPotential (ν x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * besqZeroProbe ν s x)

theorem measurable_besqZeroPotential (ν : ℝ) : Measurable (besqZeroPotential ν) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-p.2) * besqZeroProbe ν p.2 p.1)) := by
    unfold besqZeroProbe
    fun_prop
  exact hm.lintegral_prod_right' (ν := μ)

/-- The ordinary BESQ semigroup advances the time in the discounted probe. -/
theorem lintegral_besqTransition_besqZeroPotential {ν x : ℝ} (hν : 0 ≤ ν)
    (hx : 0 ≤ x) (t : Time) (ht : 0 < t) :
    (∫⁻ y, besqZeroPotential ν y ∂besqTransition ν t x) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * besqZeroProbe ν (s + (t : ℝ)) x) := by
  let _ := isMarkovKernel_besqTransition hν t
  let f := fun y s => ENNReal.ofReal (Real.exp (-s) * besqZeroProbe ν s y)
  have hf : Measurable (Function.uncurry f) := by
    unfold f Function.uncurry besqZeroProbe
    fun_prop
  unfold besqZeroPotential
  rw [lintegral_lintegral_swap (f := f) hf.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [f]
  simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_besqTransition_besqZeroProbe hν hx hs t ht]

theorem besqZeroPotential_zero {ν : ℝ} (hν : 0 ≤ ν) : besqZeroPotential ν 0 = ∞ := by
  let c := ENNReal.ofReal (Real.exp (-1))
  have hcl : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  let S := scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1))
  have hmass : (∫⁻ s in Ioo (0 : ℝ) 1, c * ENNReal.ofReal (S s)) = ∞ := by
    rw [lintegral_const_mul' _ _ hct, bessel_scale_mass_zero hν zero_lt_one]
    simp [hcl]
  apply top_unique
  rw [← hmass, besqZeroPotential]
  refine (setLIntegral_mono' measurableSet_Ioo ?_).trans
    (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0))
  intro s hs
  simp only [c, S, besqZeroProbe_eq hs.1, scaleDensity_bessel hs.1,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hs.2.le)) (Real.rpow_nonneg hs.1.le _))

theorem lintegral_besqTransition_besqZeroPotential_lt_top {ν x : ℝ}
    (hν : 0 ≤ ν) (hx : 0 ≤ x) (t : Time) (ht : 0 < t) :
    (∫⁻ y, besqZeroPotential ν y ∂besqTransition ν t x) < ∞ := by
  have ht' : 0 < (t : ℝ) := ht
  rw [lintegral_besqTransition_besqZeroPotential hν hx t ht]
  let c := (t : ℝ) ^ (-ν - 1)
  have hc : 0 ≤ c := Real.rpow_nonneg ht'.le _
  have hle : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) *
      besqZeroProbe ν (s + (t : ℝ)) x)) ≤
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (c * Real.exp (-s)) := by
    apply setLIntegral_mono' measurableSet_Ioi
    intro s hs
    apply ENNReal.ofReal_le_ofReal
    have hs' : 0 < s + (t : ℝ) := by have : 0 < s := hs; positivity
    have haux : besqZeroProbe ν (s + (t : ℝ)) x ≤ c := by
      rw [besqZeroProbe_eq hs']
      have hE : Real.exp (-x / (2 * (s + (t : ℝ)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (by positivity))
      refine (mul_le_of_le_one_right (Real.rpow_nonneg hs'.le _) hE).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ht' (by have : 0 < s := hs; linarith) (by linarith)
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left haux (Real.exp_nonneg _)
  refine hle.trans_lt ?_
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _), integral_exp_neg_Ioi_zero]
  simp

/-- The discounted boundary potential is excessive for the ordinary BESQ
semigroup. Its singular value at zero is retained in the extended integral. -/
theorem besqZeroPotential_excessive {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (-(t : ℝ))) *
        (∫⁻ y, besqZeroPotential ν y ∂besqTransition ν t x) ≤ besqZeroPotential ν x := by
  rw [lintegral_besqTransition_besqZeroPotential hν hx t ht,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let f (s : ℝ) := ENNReal.ofReal (Real.exp (-s) * besqZeroProbe ν s x)
  have hf : Measurable f := by unfold f besqZeroProbe; fun_prop
  have he (s : ℝ) : ENNReal.ofReal (Real.exp (-(t : ℝ))) *
      ENNReal.ofReal (Real.exp (-s) * besqZeroProbe ν (s + (t : ℝ)) x) = f (s + (t : ℝ)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
    have h : -(t : ℝ) + -s = -(s + (t : ℝ)) := by ring
    rw [h]
  simp_rw [he]
  let g (s : ℝ) := s + (t : ℝ)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' Ioi (t : ℝ) = Ioi 0 := by
    ext s
    change (t : ℝ) < s + (t : ℝ) ↔ 0 < s
    constructor <;> intro h <;> linarith
  have hmap : ((volume : Measure ℝ).restrict (Ioi 0)).map g = volume.restrict (Ioi (t : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map hg measurableSet_Ioi]
    rw [show (volume : Measure ℝ).map g = volume from map_add_right_eq_self volume (t : ℝ)]
  change (∫⁻ s in Ioi (0 : ℝ), f (g s)) ≤ ∫⁻ s in Ioi (0 : ℝ), f s
  rw [← lintegral_map hf hg, hmap]
  exact lintegral_mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ t from t.property))

theorem besqZeroPotential_antitone (ν : ℝ) : Antitone (besqZeroPotential ν) := by
  intro x y hxy
  unfold besqZeroPotential
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  apply ENNReal.ofReal_le_ofReal
  unfold besqZeroProbe
  have hs' : 0 < 2 * s := mul_pos (by norm_num) hs
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hxy) hs'.le))
    (Real.exp_nonneg _)) (Real.exp_nonneg _)

/-- The excessive potential becomes arbitrarily large uniformly as the
nonnegative state approaches zero. -/
theorem exists_besqZeroPotential_lt_of_lt_top {ν : ℝ} (hν : 0 ≤ ν) {b : ℝ≥0∞}
    (hb : b < ∞) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ δ, b < besqZeroPotential ν x := by
  let q (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f (x s : ℝ) := ENNReal.ofReal (Real.exp (-s) * besqZeroProbe ν s x)
  have hf (x : ℝ) : Measurable (f x) := by unfold f besqZeroProbe; fun_prop
  have hcont (s : ℝ) : Continuous (fun x => f x s) := by
    unfold f besqZeroProbe
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hq : Tendsto q atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) + 1)
      tendsto_natCast_atTop_atTop
  have hmono (s : ℝ) (hs : 0 < s) : Monotone (fun n : ℕ => f (q n) s) := by
    intro i j hij
    have hqij : q j ≤ q i := by
      apply inv_anti₀ (show 0 < (i : ℝ) + 1 by positivity)
      exact add_le_add (Nat.cast_le.mpr hij) le_rfl
    apply ENNReal.ofReal_le_ofReal
    unfold besqZeroProbe
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hqij)
        (mul_nonneg (by norm_num) hs.le))) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hsup : (⨆ n : ℕ, besqZeroPotential ν (q n)) = ∞ := by
    rw [← besqZeroPotential_zero hν]
    change (⨆ n : ℕ, ∫⁻ s, f (q n) s ∂μ) = ∫⁻ s, f 0 s ∂μ
    rw [← lintegral_iSup_ae (fun n => hf (q n))
      (fun n => (ae_restrict_mem measurableSet_Ioi).mono (fun s hs => hmono s hs (Nat.le_succ n)))]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hmono s hs)) (((hcont s).tendsto 0).comp hq)
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hsup.symm ▸ hb)
  exact ⟨q n, inv_pos.mpr (by positivity), fun x hx => hn.trans_le (besqZeroPotential_antitone ν hx)⟩

end MatrixBMDrift
