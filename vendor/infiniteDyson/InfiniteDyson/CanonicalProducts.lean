module

public import InfiniteDyson.Parameters
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! The genus-product part of Proposition 2.15. 




-/

@[expose] public section

open Filter Finset Metric Set
open scoped BigOperators Topology

namespace InfiniteDyson

noncomputable section

def genusOneProduct (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' i, genusFactor (z * (a i : ℂ))

private theorem genusFactor_entire : Differentiable ℂ genusFactor := by
  unfold genusFactor
  fun_prop

/-- A quadratic estimate sufficient for normally convergent genus-one products. -/
theorem norm_genusFactor_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖genusFactor w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h₁ := Complex.norm_exp_sub_one_sub_id_le hw
  have h₂ := Complex.norm_exp_sub_one_le hw
  calc
    ‖genusFactor w - 1‖ = ‖(Complex.exp w - 1 - w) - w * (Complex.exp w - 1)‖ := by
      congr 1
      unfold genusFactor
      ring
    _ ≤ ‖Complex.exp w - 1 - w‖ + ‖w‖ * ‖Complex.exp w - 1‖ := by
      simpa only [norm_mul] using norm_sub_le (Complex.exp w - 1 - w)
        (w * (Complex.exp w - 1))
    _ ≤ ‖w‖ ^ 2 + ‖w‖ * (2 * ‖w‖) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    _ = 3 * ‖w‖ ^ 2 := by ring

/-- Square summability implies that the absolute reciprocal-root coordinates vanish. -/
theorem tendsto_abs_of_summable_sq {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    Tendsto (fun i => |a i|) atTop (𝓝 0) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp ha.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h

/-- Canonical products converge uniformly on every compact subset of the plane,
including compact sets meeting their zeros. -/
theorem genusOneProduct_hasProdUniformlyOn {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z => genusFactor (z * (a i : ℂ))) (genusOneProduct a) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let S := max R 1
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKbound : ∀ z ∈ K, ‖z‖ ≤ S := by
    intro z hz
    have := hR hz
    exact (by simpa only [mem_closedBall, dist_zero_right] using this : ‖z‖ ≤ R).trans
      (le_max_left _ _)
  have hsmall : ∀ᶠ i in atTop, |a i| ≤ S⁻¹ :=
    (tendsto_abs_of_summable_sq ha).eventually_le_const (inv_pos.mpr hS)
  have hbound : ∀ᶠ i in atTop, ∀ z ∈ K,
      ‖genusFactor (z * (a i : ℂ)) - 1‖ ≤ (3 * S ^ 2) * (a i) ^ 2 := by
    filter_upwards [hsmall] with i hi z hz
    have hn : ‖z * (a i : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖z‖ * |a i| ≤ S * S⁻¹ := mul_le_mul (hKbound z hz) hi (abs_nonneg _) hS.le
        _ = 1 := mul_inv_cancel₀ hS.ne'
    calc
      ‖genusFactor (z * (a i : ℂ)) - 1‖ ≤ 3 * ‖z * (a i : ℂ)‖ ^ 2 := norm_genusFactor_sub_one_le hn
      _ = 3 * ‖z‖ ^ 2 * (a i) ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      _ ≤ (3 * S ^ 2) * (a i) ^ 2 := by gcongr; exact hKbound z hz
  have hcts : ∀ i, ContinuousOn (fun z : ℂ => genusFactor (z * (a i : ℂ)) - 1) K := by
    intro i
    exact ((genusFactor_entire.continuous.comp (continuous_id.mul continuous_const)).sub
      continuous_const).continuousOn
  have h := (ha.mul_left (3 * S ^ 2)).hasProdUniformlyOn_nat_one_add hK hbound hcts
  convert! h using 1 <;> simp only [add_sub_cancel]
  rfl

theorem genusOneProduct_hasProdLocallyUniformlyOn {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    HasProdLocallyUniformlyOn (fun i z => genusFactor (z * (a i : ℂ)))
      (genusOneProduct a) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  exact genusOneProduct_hasProdUniformlyOn ha hK

/-- The usual ordered partial products converge locally uniformly. -/
theorem genusOneProduct_tendstoLocallyUniformlyOn {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    TendstoLocallyUniformlyOn (fun n z => ∏ i ∈ range n, genusFactor (z * (a i : ℂ)))
      (genusOneProduct a) atTop Set.univ :=
  (genusOneProduct_hasProdLocallyUniformlyOn ha).tendstoLocallyUniformlyOn_finsetRange

/-- The convergent canonical product is entire. -/
theorem genusOneProduct_entire {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    Differentiable ℂ (genusOneProduct a) := by
  rw [← differentiableOn_univ]
  apply (genusOneProduct_tendstoLocallyUniformlyOn ha).differentiableOn _ isOpen_univ
  apply Eventually.of_forall
  intro n
  apply Differentiable.differentiableOn
  unfold genusFactor
  fun_prop

/-- The logarithmic tail after removing its linear and quadratic terms. -/
noncomputable def quadraticRemainder (w : ℂ) : ℂ :=
  Complex.log (1 - w) + w + w ^ 2 / 2

/-- Uniform cubic control of the logarithmic remainder. -/
theorem norm_quadraticRemainder_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖quadraticRemainder w‖ ≤ ‖w‖ ^ 3 := by
  have hw' : ‖-w‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_sub_logTaylor_le 2 hw'
  have ht : Complex.logTaylor 3 (-w) = -w - w ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  have hi : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖w‖) (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc
    ‖quadraticRemainder w‖ = ‖Complex.log (1 + -w) - Complex.logTaylor 3 (-w)‖ := by
      rw [ht]
      congr 1
      simp only [quadraticRemainder, sub_eq_add_neg]
      ring
    _ ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := by convert h using 1; norm_num
    _ ≤ ‖w‖ ^ 3 * 2 / 3 := by gcongr
    _ ≤ ‖w‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg w) 3]

/-- Genus-two factor used only as an intermediate tool for the proof. -/
noncomputable def quadraticFactor (w : ℂ) : ℂ :=
  (1 - w) * Complex.exp (w + w ^ 2 / 2)

theorem quadraticFactor_eq_exp_remainder {w : ℂ} (hw : ‖w‖ < 1) :
    quadraticFactor w = Complex.exp (quadraticRemainder w) := by
  have hn : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    simp only [this, norm_one, lt_self_iff_false] at hw
  rw [quadraticRemainder, Complex.exp_add, Complex.exp_add, Complex.exp_log hn,
    quadraticFactor, Complex.exp_add]
  ring

/-- Removing the quadratic term makes factor deviations cubic. -/
theorem norm_quadraticFactor_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖quadraticFactor w - 1‖ ≤ 2 * ‖w‖ ^ 3 := by
  have hr := norm_quadraticRemainder_le hw
  have hr' : ‖quadraticRemainder w‖ ≤ 1 := by
    have hcube : ‖w‖ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg w) hw 3
    exact hr.trans (hcube.trans (by norm_num))
  rw [quadraticFactor_eq_exp_remainder (by linarith)]
  exact (Complex.norm_exp_sub_one_le hr').trans (mul_le_mul_of_nonneg_left hr (by norm_num))

theorem quadraticFactor_entire : Differentiable ℂ quadraticFactor := by
  unfold quadraticFactor
  fun_prop

/-- A coarse bound for the finitely many large factors. -/
theorem norm_quadraticFactor_sub_one_le_large {w : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) :
    ‖quadraticFactor w - 1‖ ≤ (1 + B) * Real.exp (B + B ^ 2 / 2) + 1 := by
  have harg : ‖w + w ^ 2 / 2‖ ≤ B + B ^ 2 / 2 := by
    calc
      _ ≤ ‖w‖ + ‖w ^ 2 / 2‖ := norm_add_le _ _
      _ = ‖w‖ + ‖w‖ ^ 2 / 2 := by norm_num [norm_div, norm_pow]
      _ ≤ B + B ^ 2 / 2 := by gcongr
  calc
    ‖quadraticFactor w - 1‖ ≤ ‖quadraticFactor w‖ + 1 := by simpa using norm_sub_le (quadraticFactor w) 1
    _ ≤ (1 + B) * Real.exp (B + B ^ 2 / 2) + 1 := by
      unfold quadraticFactor
      rw [norm_mul]
      gcongr
      · exact (norm_sub_le _ _).trans (by simpa using add_le_add_left hw 1)
      · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr harg)

/-- Converting the ordered square bound to a summable cubic majorant. -/
theorem cube_le_rank_majorant {a K : ℝ} (hK : 0 ≤ K) (i : ℕ)
    (ha : ((i : ℝ) + 1) * a ^ 2 ≤ K) :
    |a| ^ 3 ≤ K ^ (3 / 2 : ℝ) / ((i : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hsq : a ^ 2 ≤ K / ((i : ℝ) + 1) := by
    rw [le_div_iff₀ hi]
    nlinarith [ha]
  have heq : (a ^ 2) ^ (3 / 2 : ℝ) = |a| ^ 3 := by
    rw [← sq_abs, ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a)]
    norm_num
  have hr := Real.rpow_le_rpow (sq_nonneg a) hsq (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [heq, Real.div_rpow hK hi.le] at hr
  exact hr

/-- On a fixed disk, the deviations of all genus-two factors in an ordered,
square-bounded family have a common summable bound. -/
theorem exists_quadraticFactor_majorant {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (i : ℕ) (a : ℝ) (z : ℂ),
      ((i : ℝ) + 1) * a ^ 2 ≤ K → ‖z‖ ≤ R →
      ‖quadraticFactor (z * (a : ℂ)) - 1‖ ≤ u i := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * R ^ 2 * K)
  let B := R * (K + 1)
  let C := (1 + B) * Real.exp (B + B ^ 2 / 2) + 1
  let D := 2 * R ^ 3 * K ^ (3 / 2 : ℝ)
  let u (i : ℕ) := if i < M then C else D / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)
  have hs : Summable (fun i : ℕ => D / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    have hp := ((Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)).mul_left D
    have habs' (i : ℕ) : |(i : ℝ) + 1| = (i : ℝ) + 1 := abs_of_nonneg (by positivity)
    simpa only [habs', mul_one_div] using hp
  refine ⟨u, hs.congr_cofinite ?_, ?_⟩
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop M] with i hi
    simp only [u, ite_eq_right (Nat.not_lt.mpr hi)]
  · intro i a z ha hz
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have ha2 : a ^ 2 ≤ K := by
      nlinarith [sq_nonneg a, Nat.cast_nonneg (α := ℝ) i]
    have habs : |a| ≤ K + 1 := by
      nlinarith [abs_nonneg a, sq_abs a, sq_nonneg K]
    dsimp only [u]
    split_ifs with hsmall
    · apply norm_quadraticFactor_sub_one_le_large (by positivity : 0 ≤ B)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hz habs (abs_nonneg a) hR
    · have hMi : M ≤ i := Nat.le_of_not_lt hsmall
      have hcast : (M : ℝ) ≤ i := by exact_mod_cast hMi
      have hw : ‖z * (a : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm : (i : ℝ) + 1 ≥ 4 * R ^ 2 * K := by linarith
        have hbound : (R * |a|) ^ 2 ≤ 1 / 4 := by
          have hprod := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * R ^ 2)
          have ht : ((i : ℝ) + 1) * (4 * R ^ 2 * a ^ 2) ≤ ((i : ℝ) + 1) * 1 := by nlinarith
          have hu := (mul_le_mul_iff_of_pos_left hi).mp ht
          nlinarith [sq_abs a]
        have hn : 0 ≤ R * |a| := mul_nonneg hR (abs_nonneg _)
        have : R * |a| ≤ 1 / 2 := by nlinarith
        exact (mul_le_mul_of_nonneg_right hz (abs_nonneg a)).trans this
      calc
        _ ≤ 2 * ‖z * (a : ℂ)‖ ^ 3 := norm_quadraticFactor_sub_one_le hw
        _ = 2 * ‖z‖ ^ 3 * |a| ^ 3 := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]; ring
        _ ≤ 2 * R ^ 3 * (K ^ (3 / 2 : ℝ) / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
          gcongr
          exact cube_le_rank_majorant hK i ha
        _ = _ := by dsimp [D]; ring

noncomputable def quadraticProduct (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' i, quadraticFactor (z * (a i : ℂ))

/-- Uniform convergence of genus-two canonical products for coordinate-convergent
families with the ordered square bound. This implements the finite-factor/tail step. -/
theorem quadraticProduct_tendstoUniformlyOn {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hbound : ∀ᶠ n in atTop, ∀ i : ℕ, ((i : ℝ) + 1) * (a n i) ^ 2 ≤ C)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => quadraticProduct (a n)) (quadraticProduct b) atTop K := by
  by_cases hKe : K = ∅
  · simp [hKe, TendstoUniformlyOn]
  have : Nonempty K := by simpa only [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty] using hKe
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hzR (z : K) : ‖(z : ℂ)‖ ≤ R :=
    (show ‖(z : ℂ)‖ ≤ r by simpa only [Metric.mem_closedBall, dist_zero_right] using hr z.property).trans (le_max_left _ _)
  obtain ⟨u, hu, hmajor⟩ := exists_quadraticFactor_majorant hC hR
  have hu0 (i : ℕ) : 0 ≤ u i := by
    have hh := hmajor i 0 0 (by simpa using hC) (by simpa using hR)
    simpa only [Complex.ofReal_zero, mul_zero, quadraticFactor, zero_pow (by decide : 2 ≠ 0),
      zero_div, add_zero, Complex.exp_zero, sub_zero, mul_one, sub_self, norm_zero] using hh
  have hb (i : ℕ) : ((i : ℝ) + 1) * (b i) ^ 2 ≤ C :=
    le_of_tendsto ((ha i).pow 2 |>.const_mul ((i : ℝ) + 1))
      (hbound.mono fun n hn => hn i)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (t : ℝ) : C(K, ℂ) := ⟨fun z => quadraticFactor ((z : ℂ) * (t : ℂ)) - 1,
    by exact (quadraticFactor_entire.continuous.comp
      (continuous_subtype_val.mul continuous_const)).sub continuous_const⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry F
    change Continuous (fun p : ℝ × K => quadraticFactor ((p.2 : ℂ) * (p.1 : ℂ)) - 1)
    exact (quadraticFactor_entire.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).mul
        (Complex.continuous_ofReal.comp continuous_fst))).sub continuous_const
  have hn : ∀ᶠ n in atTop, ∀ i, ‖F (a n i)‖ ≤ u i := by
    filter_upwards [hbound] with n hn i
    rw [ContinuousMap.norm_le _ (hu0 i)]
    exact fun z => hmajor i (a n i) z (hn i) (hzR z)
  have hbF (i : ℕ) : ‖F (b i)‖ ≤ u i := by
    rw [ContinuousMap.norm_le _ (hu0 i)]
    exact fun z => hmajor i (b i) z (hb i) (hzR z)
  have hbM : Multipliable (fun i => 1 + F (b i)) :=
    multipliable_one_add_of_summable (hu.of_norm_bounded (by simpa only [norm_norm] using hbF))
  have hM : ∀ᶠ n in atTop, Multipliable (fun i => 1 + F (a n i)) := by
    filter_upwards [hn] with n hn
    exact multipliable_one_add_of_summable (hu.of_norm_bounded (by simpa only [norm_norm] using hn))
  have ht := tendsto_tprod_one_add_of_dominated_convergence hu
    (fun i => hF.continuousAt.tendsto.comp (ha i)) hn
  have htU := ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, ← tendstoUniformlyOn_univ]
  apply ((tendstoUniformlyOn_univ.mpr htU).congr ?_).congr_right ?_
  · filter_upwards [hM] with n hn z _
    have he := ContinuousMap.tprod_apply hn z
    trans ∏' i, (1 + F (a n i)) z
    · exact he.symm
    · apply tprod_congr
      intro i
      change 1 + (quadraticFactor ((z : ℂ) * (a n i : ℂ)) - 1) = _
      ring
  · intro z _
    have he := ContinuousMap.tprod_apply hbM z
    trans ∏' i, (1 + F (b i)) z
    · exact he.symm
    · apply tprod_congr
      intro i
      change 1 + (quadraticFactor ((z : ℂ) * (b i : ℂ)) - 1) = _
      ring

/-- Relation between the intermediate genus-two product and equation (1). -/
theorem quadraticProduct_eq_genusOneProduct {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    quadraticProduct a z = genusOneProduct a z *
      Complex.exp (z ^ 2 / 2 * (↑(∑' i, (a i) ^ 2) : ℂ)) := by
  have hs : HasSum (fun i => ((a i) ^ 2 : ℂ)) (↑(∑' i, (a i) ^ 2) : ℂ) :=
    by simpa only [Complex.ofReal_pow] using Complex.hasSum_ofReal.mpr ha.hasSum
  have he := (hs.mul_left (z ^ 2 / 2)).cexp
  have hc := (genusOneProduct_hasProdLocallyUniformlyOn ha).hasProd (Set.mem_univ z)
  have hp := hc.mul he
  unfold quadraticProduct
  calc
    _ = ∏' i, genusFactor (z * (a i : ℂ)) * Complex.exp (z ^ 2 / 2 * (↑((a i) ^ 2) : ℂ)) := by
      apply tprod_congr
      intro i
      simp only [quadraticFactor, genusFactor, Complex.ofReal_pow]
      rw [Complex.exp_add, show (z * (a i : ℂ)) ^ 2 / 2 =
        z ^ 2 / 2 * (a i : ℂ) ^ 2 by ring]
      ring
    _ = _ := by simpa only [Function.comp_apply, Complex.ofReal_pow] using hp.tprod_eq

end
end InfiniteDyson
