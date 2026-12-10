module

public import InfiniteDyson.DenseSaddleMapDisplacementBound
public import InfiniteDyson.DenseSaddleHeight
public import InfiniteDyson.DenseSaddleCurvePairedMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual finite saddle inversion in Assiotis–Li v1 Proposition 5.9.
The height, map, and interval of uniqueness are the source's chosen objects. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical

namespace InfiniteDyson

private theorem eventually_denseHeight_le_identity {q r : ℝ} (hq : q < 2) :
    ∀ᶠ u : ℝ in atTop, r * u ^ (q - 1) ≤ u := by
  have hdecay : Tendsto (fun u : ℝ => r * u ^ (q - 2)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul r
  filter_upwards [hdecay.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  have hh := mul_le_mul_of_nonneg_right hu.le hu0.le
  have he : u ^ (q - 2) * u = u ^ (q - 1) := by
    calc
      _ = u ^ (q - 2) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hu0]; congr 1; ring
  simpa only [mul_assoc, he, one_mul] using hh

private theorem eventually_denseDisplacement_small {q M : ℝ} (hq : q < 2) (hM : 0 < M) :
    ∀ᶠ u : ℝ in atTop, M * u ^ (q - 1) * Real.log (2 + u) < u / 2 := by
  let s := 2 - q
  have hs : 0 < s := sub_pos.mpr hq
  let B := (3 : ℝ) ^ s
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  let ε := 1 / (4 * M * B)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlog := ((isLittleO_log_rpow_atTop hs).comp_tendsto
    (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)).bound hε
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with u hu hu1
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hU : 0 < 2 + u := by linarith
  dsimp only [Function.comp_apply, id_eq] at hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_pos (Real.rpow_pos_of_pos hU s)] at hu
  have hp : (2 + u) ^ s ≤ B * u ^ s := by
    rw [show B = (3 : ℝ) ^ s from rfl, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hu0.le]
    exact Real.rpow_le_rpow hU.le (by linarith) hs.le
  have hlog' := hu.trans (mul_le_mul_of_nonneg_left hp hε.le)
  have hh := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ M * u ^ (q - 1) by positivity)
  have he : M * u ^ (q - 1) * (ε * (B * u ^ s)) = u / 4 := by
    have hpow : u ^ (q - 1) * u ^ s = u := by
      rw [← Real.rpow_add hu0]
      dsimp [s]
      rw [show q - 1 + (2 - q) = 1 by ring, Real.rpow_one]
    calc
      _ = (M * ε * B) * (u ^ (q - 1) * u ^ s) := by ring
      _ = u / 4 := by rw [hpow]; dsimp [ε]; field_simp
  rw [he] at hh
  nlinarith

/-- One fixed source lower cutoff works for all heights and real maps in
the entire finite interior range. Both comparison and small displacement
are proved for the chosen saddle height, rather than supplied as inputs. -/
theorem exists_denseSaddleCurve_interior_control {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C C₀ c₀ U₀ t : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2)
    (hC : 0 < C) (hc₀ : 0 < c₀) (ht : 0 < t)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q))
    (hLower : ∀ u r : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ r → r ≤ u / 4 →
      c₀ * r * u ^ (q - 1) ≤ (ξ.mass (Icc (u - r) (u + r) ∩ Ioi 0)).toReal) :
    ∃ U l r K : ℝ, 0 < U ∧ 0 < l ∧ l < r ∧ 0 < K ∧
      ∀ N : ℕ, 1 ≤ N → ∀ u : ℝ, U ≤ u → u ≤ a N / 4 →
        0 < denseSaddleHeight a N t u ∧
        l * u ^ (q - 1) ≤ denseSaddleHeight a N t u ∧
        denseSaddleHeight a N t u ≤ r * u ^ (q - 1) ∧
        |denseSaddleCurveMap a N t u - u| ≤ K * u ^ (q - 1) * Real.log (2 + u) ∧
        |denseSaddleCurveMap a N t u - u| < u / 2 := by
  obtain ⟨l, r, hl, hlr, hBracket⟩ := exists_denseSaddleHeight_bracket
    ha hξ hq hq₂ hC hc₀ ht hUpper hLower
  obtain ⟨K, hK, hMap⟩ := exists_denseSaddleMap_displacement_bound ha hξ hq hq₂ hC hl ht hUpper
  have hAll : ∀ᶠ u : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → u ≤ a N / 4 →
      0 < denseSaddleHeight a N t u ∧
      l * u ^ (q - 1) ≤ denseSaddleHeight a N t u ∧
      denseSaddleHeight a N t u ≤ r * u ^ (q - 1) ∧
      |denseSaddleCurveMap a N t u - u| ≤ K * u ^ (q - 1) * Real.log (2 + u) ∧
      |denseSaddleCurveMap a N t u - u| < u / 2 := by
    filter_upwards [hBracket, eventually_denseHeight_le_identity (r := r) hq₂,
      eventually_denseDisplacement_small hq₂ hK, eventually_ge_atTop (1 : ℝ)]
      with u hB hSmall hErr hu N hN huN
    obtain ⟨v, hlo, hhi, hv, hEq, _hunique⟩ := hB N hN huN
    have he := denseSaddleHeight_eq_of_positive_solution a hN ht hv hEq
    have hMap' := hMap N u v hu hv (hhi.trans hSmall) hlo
    have hcurve : denseSaddleCurveMap a N t u = denseSaddleMap a N t u v := by
      rw [denseSaddleCurveMap, he]
    rw [he, hcurve]
    exact ⟨hv,hlo,hhi,hMap',hMap'.trans_lt hErr⟩
  obtain ⟨U, hU⟩ := eventually_atTop.mp hAll
  refine ⟨max 1 U, l, r, K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hl, hlr, hK, ?_⟩
  intro N hN u hu huN
  exact hU u ((le_max_right _ _).trans hu) N hN huN

/-- Proposition 5.9: the actual real saddle map has exactly one inverse
in the fixed interior interval. Its position and height have the source
`x/2`, `2x`, and `x^(q-1)` bounds, uniformly in the finite truncation. -/
theorem exists_denseSaddle_inversion {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C C₀ c₀ U₀ t : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2)
    (hC : 0 < C) (hc₀ : 0 < c₀) (ht : 0 < t)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q))
    (hLower : ∀ u r : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ r → r ≤ u / 4 →
      c₀ * r * u ^ (q - 1) ≤ (ξ.mass (Icc (u - r) (u + r) ∩ Ioi 0)).toReal) :
    ∃ U R c₁ C₁ : ℝ, 0 < U ∧ 0 < R ∧ 0 < c₁ ∧ 0 < C₁ ∧ 2 * U ≤ R ∧
      (∀ N : ℕ, 1 ≤ N → ∀ u ∈ Icc U (a N / 4),
        0 < denseSaddleHeight a N t u ∧ t * denseSaddleResolvent a N 2 u (denseSaddleHeight a N t u) = 1) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ, R ≤ x → x ≤ a N / 16 →
        ∃ u ∈ Icc U (a N / 4), denseSaddleCurveMap a N t u = x ∧
          x / 2 ≤ u ∧ u ≤ 2 * x ∧
          c₁ * x ^ (q - 1) ≤ denseSaddleHeight a N t u ∧
          denseSaddleHeight a N t u ≤ C₁ * x ^ (q - 1) ∧
          ∀ w ∈ Icc U (a N / 4), denseSaddleCurveMap a N t w = x → w = u := by
  obtain ⟨U,l,r,K,hU,hl,hlr,_hK,hControl⟩ :=
    exists_denseSaddleCurve_interior_control ha hξ hq hq₂ hC hc₀ ht hUpper hLower
  let c₁ := l * (1 / 2 : ℝ) ^ (q - 1)
  let C₁ := r * (2 : ℝ) ^ (q - 1)
  have hr : 0 < r := hl.trans hlr
  refine ⟨U, 2 * U, c₁, C₁, hU, by positivity, by dsimp [c₁]; positivity,
    by dsimp [C₁]; positivity, le_rfl, ?_, ?_⟩
  · intro N hN u hu
    have h := (hControl N hN u hu.1 hu.2).1
    exact ⟨h,denseSaddleHeight_spec a N t u h⟩
  · intro N hN x hx hxN
    have hx0 : 0 < x := (mul_pos (by norm_num) hU).trans_le hx
    have hleft : x / 2 ∈ Icc U (a N / 4) := ⟨by linarith, by linarith⟩
    have hright : 2 * x ∈ Icc U (a N / 4) := ⟨by linarith, by linarith⟩
    have hPos (u : ℝ) (hu : u ∈ Icc U (a N / 4)) : 0 < denseSaddleHeight a N t u :=
      (hControl N hN u hu.1 hu.2).1
    have hMono := denseSaddleCurveMap_strictMonoOn a hN ht (convex_Icc U (a N / 4)) hPos
    have hsub : Icc (x / 2) (2 * x) ⊆ Icc U (a N / 4) :=
      Icc_subset_Icc hleft.1 hright.2
    have hCont : ContinuousOn (denseSaddleCurveMap a N t) (Icc (x / 2) (2 * x)) := by
      intro u hu
      exact (hasDerivAt_denseSaddleCurveMap a hN ht (hPos u (hsub hu))).continuousAt.continuousWithinAt
    have hSmall₁ := (hControl N hN (x / 2) hleft.1 hleft.2).2.2.2.2
    have hSmall₂ := (hControl N hN (2 * x) hright.1 hright.2).2.2.2.2
    have hXleft : denseSaddleCurveMap a N t (x / 2) < x := by
      have hh := (abs_lt.mp hSmall₁).2
      linarith
    have hXright : x < denseSaddleCurveMap a N t (2 * x) := by
      have hh := (abs_lt.mp hSmall₂).1
      linarith
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc (by linarith : x / 2 ≤ 2 * x) hCont
      ⟨hXleft.le, hXright.le⟩
    have huI := hsub hu
    obtain ⟨_hv,hlo,hhi,_hdisp,_hsmall⟩ := hControl N hN u huI.1 huI.2
    have hθ : 0 ≤ q - 1 := (sub_pos.mpr hq).le
    have hxPow : (x / 2) ^ (q - 1) = (1 / 2 : ℝ) ^ (q - 1) * x ^ (q - 1) := by
      rw [show x / 2 = (1 / 2 : ℝ) * x by ring, Real.mul_rpow (by norm_num) hx0.le]
    have hxPow' : (2 * x) ^ (q - 1) = (2 : ℝ) ^ (q - 1) * x ^ (q - 1) :=
      Real.mul_rpow (by norm_num) hx0.le
    have hLo := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ x / 2) hu.1 hθ) hl.le).trans hlo
    have hHi := hhi.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hu.1] : 0 ≤ u) hu.2 hθ) hr.le)
    rw [hxPow] at hLo
    rw [hxPow'] at hHi
    refine ⟨u,huI,he,hu.1,hu.2,?_,?_,?_⟩
    · simpa only [c₁,mul_assoc] using hLo
    · simpa only [C₁,mul_assoc] using hHi
    · intro w hw hew
      exact hMono.injOn hw huI (hew.trans he.symm)

end InfiniteDyson
