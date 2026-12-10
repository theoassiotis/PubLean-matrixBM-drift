module

public import InfiniteDyson.RestartDysonCoordinateConcentrationGradient

/-! Exact one-Lipschitz compact approximations to an ordered coordinate.
A cone clamp avoids any dimension factor or loss in the Lipschitz constant. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology BigOperators CompactlySupported
namespace InfiniteDyson
noncomputable section

variable {ι : Type*} [Fintype ι]

def coordinateConeClip (R : ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  max (-max (R-‖x‖) 0) (min (max (R-‖x‖) 0) (x i))

theorem coordinateConeClip_lipschitz (R : ℝ) (i : ι) : LipschitzWith 1 (coordinateConeClip R i) := by
  have hb : LipschitzWith 1 (fun x : ι → ℝ => R-‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    rw [show R-‖x‖-(R-‖y‖) = ‖y‖-‖x‖ by ring]
    exact (abs_norm_sub_norm_le y x).trans_eq (dist_eq_norm y x).symm |>.trans_eq (dist_comm y x)
  have hc := hb.max_const 0
  convert hc.neg.max (hc.min (LipschitzWith.eval i)) using 1 <;>
    simp [coordinateConeClip,Pi.neg_apply,Function.eval]
  all_goals rfl

theorem coordinateConeClip_abs_le (R : ℝ) (i : ι) (x : ι → ℝ) :
    |coordinateConeClip R i x| ≤ |x i| := by
  have hc : 0 ≤ max (R-‖x‖) 0 := le_max_right _ _
  unfold coordinateConeClip
  apply abs_le.mpr
  constructor
  · apply le_trans ?_ (le_max_right _ _)
    exact le_min (by linarith [abs_nonneg (x i)]) (neg_abs_le _)
  · apply max_le
    · linarith [abs_nonneg (x i)]
    · exact (min_le_right _ _).trans (le_abs_self _)

theorem coordinateConeClip_hasCompactSupport (R : ℝ) (i : ι) : HasCompactSupport (coordinateConeClip R i) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ι → ℝ) R)
  intro x hx
  have hh : R ≤ ‖x‖ := (lt_of_not_ge (fun hh => hx (by simpa [Metric.mem_closedBall,dist_zero_right] using hh))).le
  have hc : max (R-‖x‖) 0 = 0 := max_eq_right (sub_nonpos.mpr hh)
  unfold coordinateConeClip
  rw [hc,neg_zero,max_eq_left (min_le_left _ _)]

def coordinateCompactClip (R : ℝ) (i : ι) : C_c((ι → ℝ),ℝ) :=
  ⟨⟨coordinateConeClip R i,(coordinateConeClip_lipschitz R i).continuous⟩,
    coordinateConeClip_hasCompactSupport R i⟩

theorem finiteRow_norm_sub_le_euclideanDistance (x y : ι → ℝ) :
    ‖x-y‖ ≤ finiteRowEuclideanDistance x y := by
  apply (pi_norm_le_iff_of_nonneg (finiteRowEuclideanDistance_nonneg x y)).mpr
  intro i
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using finiteRow_coordinate_abs_le_distance x y i

theorem coordinateCompactClip_euclidean_lipschitz (R : ℝ) (i : ι) (x y : ι → ℝ) :
    |coordinateCompactClip R i x-coordinateCompactClip R i y| ≤ finiteRowEuclideanDistance x y := by
  apply le_trans ?_ (finiteRow_norm_sub_le_euclideanDistance x y)
  have hh := (coordinateConeClip_lipschitz R i).dist_le_mul x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm] at hh
  exact hh

theorem coordinateCompactClip_eventually_eq (i : ι) (x : ι → ℝ) :
    ∀ᶠ N : ℕ in atTop, coordinateCompactClip (N:ℝ) i x = x i := by
  obtain ⟨M,hM⟩ := exists_nat_gt (‖x‖+|x i|)
  filter_upwards [eventually_ge_atTop M] with N hN
  have hn : ‖x‖+|x i| ≤ (N:ℝ) := hM.le.trans (by exact_mod_cast hN)
  have hc : |x i| ≤ max ((N:ℝ)-‖x‖) 0 := le_trans (by linarith) (le_max_left _ _)
  have hupper := (le_abs_self (x i)).trans hc
  have hlower : -max ((N:ℝ)-‖x‖) 0 ≤ x i := by linarith [neg_abs_le (x i)]
  change max (-max ((N:ℝ)-‖x‖) 0) (min (max ((N:ℝ)-‖x‖) 0) (x i)) = x i
  rw [min_eq_right hupper,max_eq_right hlower]

theorem coordinateCompactClip_tendsto (i : ι) (x : ι → ℝ) :
    Tendsto (fun N : ℕ => coordinateCompactClip (N:ℝ) i x) atTop (𝓝 (x i)) :=
  Filter.Tendsto.congr' (Filter.EventuallyEq.symm (coordinateCompactClip_eventually_eq i x)) tendsto_const_nhds

end
end InfiniteDyson
