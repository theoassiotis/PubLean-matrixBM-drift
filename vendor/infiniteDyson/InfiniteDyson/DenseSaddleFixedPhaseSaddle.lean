module

public import InfiniteDyson.DenseSaddleFixedPhaseProduct
public import InfiniteDyson.DenseSaddleMapDisplacementBound
public import InfiniteDyson.DenseSaddleVerticalPhaseGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform subquadratic upper bounds at the actual finite saddle,
using the checked displacement estimate (5.19). -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace InfiniteDyson
noncomputable section

/-- The exact displacement scale is uniformly sublinear for every q<2. -/
theorem eventually_denseDisplacement_le_mul {q M η : ℝ}
    (hq : q < 2) (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ u : ℝ in atTop, M*u^(q-1)*Real.log (2+u) ≤ η*u := by
  let s := 2-q
  have hs : 0 < s := sub_pos.mpr hq
  let B := (3:ℝ)^s
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  let ε := η/(2*M*B)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlog := ((isLittleO_log_rpow_atTop hs).comp_tendsto
    (tendsto_atTop_add_const_left atTop (2:ℝ) tendsto_id)).bound hε
  filter_upwards [hlog,eventually_ge_atTop (1:ℝ)] with u hu hu1
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hU : 0 < 2+u := by linarith
  dsimp only [Function.comp_apply,id_eq] at hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_pos (Real.rpow_pos_of_pos hU s)] at hu
  have hp : (2+u)^s ≤ B*u^s := by
    rw [show B=(3:ℝ)^s from rfl,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hu0.le]
    exact Real.rpow_le_rpow hU.le (by linarith) hs.le
  have hh := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hp hε.le))
    (show 0 ≤ M*u^(q-1) by positivity)
  have he : M*u^(q-1)*(ε*(B*u^s)) = (η/2)*u := by
    have hpow : u^(q-1)*u^s=u := by
      rw [← Real.rpow_add hu0]
      dsimp [s]
      rw [show q-1+(2-q)=1 by ring,Real.rpow_one]
    calc
      _ = (M*ε*B)*(u^(q-1)*u^s) := by ring
      _ = _ := by rw [hpow]; dsimp [ε]; field_simp
  rw [he] at hh
  exact hh.trans (by nlinarith)

/-- The normalized paired-product upper estimate makes the saddle phase
uniformly subquadratic, at every prescribed error coefficient. -/
theorem exists_denseSaddleVerticalPhase_subquadratic_bound
    {a : ℕ → ℝ} (hs : Summable (fun j : ℕ => (a (j+1))⁻¹^2))
    {t q M ε : ℝ} (ht : 0 < t) (hq : q < 2) (hM : 0 < M) (hε : 0 < ε) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ N u v x,
      R ≤ u → 0 ≤ v → v ≤ u → u ≤ 2*x →
      |x-u| ≤ M*u^(q-1)*Real.log (2+u) →
      denseSaddleVerticalPhase a N t u x v ≤ C+ε*x^2 := by
  let η := Real.sqrt (t*ε)/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_denseDisplacement_le_mul hq hM hη)
  obtain ⟨C,hC,hProd⟩ := exists_denseSaddlePairedPolynomial_log_bound hs
    (show 0 < ε/32 by positivity)
  refine ⟨max R 1,C,lt_of_lt_of_le zero_lt_one (le_max_right _ _),hC,?_⟩
  intro N u v x hu hv hvu hux hdisp
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hx0 : 0 ≤ x := by linarith
  have hd : |u-x| ≤ Real.sqrt (t*ε)*x := by
    rw [abs_sub_comm]
    exact (hdisp.trans (hR u ((le_max_left _ _).trans hu))).trans
      (by dsimp [η]; nlinarith [Real.sqrt_nonneg (t*ε)])
  have hd2 : (u-x)^2 ≤ (t*ε)*x^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (u-x)) hd 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at h
    exact h
  let z : ℂ := (u:ℂ)+Complex.I*(v:ℂ)
  have hn : ‖z‖ ≤ 4*x := by
    calc
      ‖z‖ ≤ ‖(u:ℂ)‖+‖Complex.I*(v:ℂ)‖ := norm_add_le _ _
      _ = |u|+|v| := by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      _ ≤ 4*x := by rw [abs_of_nonneg (by linarith),abs_of_nonneg hv]; linarith
  have hn2 : ‖z‖^2 ≤ 16*x^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg z) hn 2
    nlinarith
  have hp := hProd N z
  have hg : ((u-x)^2-v^2)/(2*t) ≤ ε/2*x^2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*t)).mpr
    nlinarith [sq_nonneg v]
  unfold denseSaddleVerticalPhase
  change ((u-x)^2-v^2)/(2*t)+Real.log ‖denseSaddlePairedPolynomial a N z‖ ≤ _
  nlinarith

end
end InfiniteDyson
