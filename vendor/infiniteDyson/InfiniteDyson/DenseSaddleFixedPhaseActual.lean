module

public import InfiniteDyson.DenseSaddleFixedPhaseSource

/-! The fixed-carrier gap for the actual finite saddle selected by
Proposition 5.9, with original UC/LC as the only row estimates. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace InfiniteDyson
noncomputable section

private theorem eventually_densePower_le_identity {q r : ℝ} (hq : q < 2) :
    ∀ᶠ u : ℝ in atTop, r*u^(q-1) ≤ u := by
  have hdecay : Tendsto (fun u : ℝ => r*u^(q-2)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul r
  filter_upwards [hdecay.eventually_le_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with u hu hu0
  have hh := mul_le_mul_of_nonneg_right hu hu0.le
  have he : u^(q-2)*u=u^(q-1) := by
    calc _ = u^(q-2)*u^(1:ℝ) := by rw [Real.rpow_one]
         _ = _ := by rw [← Real.rpow_add hu0]; congr 1; ring
  simpa only [mul_assoc,he,one_mul] using hh

/-- The original symmetric row estimates construct the actual saddle
and give its quadratic gap from every point on a fixed compact carrier
avoiding the real roots. No displacement, height, inversion, product-growth,
or compact product-lower hypothesis remains. -/
theorem exists_actual_denseSaddle_fixed_carrier_gap
    {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool} {q C C₀ c₀ U₀ t : ℝ}
    (ha : PositiveRootSequence a) (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hq : 1 < q) (hq₂ : q < 2) (hC : 0 < C) (hc₀ : 0 < c₀) (ht : 0 < t)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u-r) (u+r))).toReal ≤
      C*(1+r*(1+u)^(q-1)+r^q))
    (hLower : ∀ u r : ℝ, U₀ ≤ u → C₀*u^(1-q) ≤ r → r ≤ u/4 →
      c₀*r*u^(q-1) ≤ (ξ.mass (Icc (u-r) (u+r) ∩ Ioi 0)).toReal)
    {K : Set ℂ} (hK : IsCompact K)
    (hAvoid : ∀ z ∈ K, ∀ j : ℕ, z ≠ (a (j+1):ℂ) ∧ z ≠ -(a (j+1):ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ, R ≤ x → x ≤ a N/16 →
      ∃ u : ℝ, 0 < u ∧ u ≤ a N/4 ∧ denseSaddleCurveMap a N t u=x ∧
        x/2 ≤ u ∧ u ≤ 2*x ∧ 0 < denseSaddleHeight a N t u ∧
        t*denseSaddleResolvent a N 2 u (denseSaddleHeight a N t u)=1 ∧
        ∀ z ∈ K, x^2/(16*t) ≤ denseSaddleRealPhase a N t x z-
          denseSaddleVerticalPhase a N t u x (denseSaddleHeight a N t u) := by
  obtain ⟨U,l,r,M,hU,hl,hlr,hM,hControl⟩ := exists_denseSaddleCurve_interior_control
    ha hξ hq hq₂ hC hc₀ ht hUpper hLower
  obtain ⟨V,hV⟩ := eventually_atTop.mp (eventually_densePower_le_identity (r := r) hq₂)
  obtain ⟨U',R',c,C₁,hU',hR',hc,hC₁,hUR,hCritical,hInv⟩ := exists_denseSaddle_inversion
    ha hξ hq hq₂ hC hc₀ ht hUpper hLower
  obtain ⟨Rg,hRg,hGap⟩ := exists_denseSaddleFixed_carrier_gap_of_upper_counts
    ha hξ hq hq₂ hC hl ht hUpper hK hAvoid
  let W := max U (max V 1)
  let R := max R' (max Rg (2*W))
  refine ⟨R,lt_of_lt_of_le hR' (le_max_left _ _),?_⟩
  intro N hN x hx hxN
  obtain ⟨u,hu,hEq,hlu,hhu,hlo,hhi,hUnique⟩ := hInv N hN x
    ((le_max_left _ _).trans hx) hxN
  have hxW : 2*W ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have huU : U ≤ u := by have hh := le_max_left U (max V 1); linarith
  have huV : V ≤ u := by have hh := (le_max_left V 1).trans (le_max_right U (max V 1)); linarith
  have hu1 : 1 ≤ u := by have hh := (le_max_right V 1).trans (le_max_right U (max V 1)); linarith
  obtain ⟨hv,hLow,hHigh,hDisp,hSmall⟩ := hControl N hN u huU hu.2
  have hVU : denseSaddleHeight a N t u ≤ u := hHigh.trans (hV u huV)
  have hCrit := (hCritical N hN u hu).2
  refine ⟨u,by linarith,hu.2,hEq,hlu,hhu,hv,hCrit,fun z hz => ?_⟩
  apply hGap N u (denseSaddleHeight a N t u) x z
    ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) hu1 hv hVU hLow hlu hhu _ hz
  exact hEq

end
end InfiniteDyson
