module
public import MatrixBMDrift.Section5BesqArrayOriginPushOccupation

/-! Concrete compact spatial domination for separate BESQ push estimates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- The actual BESQ bracket is bounded explicitly on the carrier chart.
The bound is independent of the drift rates and of the top-row law. -/
theorem arrayContactCutoff_besq_curvature_domination {n : ℕ}
    (i j : Particle n) (hij : i ≠ j) (m : ℕ) (ε : ℝ)
    (x : HalfArray n) (hx : InHalfArray x) :
    ENNReal.ofReal ((1/2:ℝ)*softAbsoluteCurvature ε (x i.1 i.2-x j.1 j.2)*
      (4*x i.1 i.2+4*x j.1 j.2)*arrayContactCutoff m x) ≤
    arrayNeighborCurvatureCost i j hij (fun _ => 0)
      (-(m+1:ℝ)) (m+1:ℝ) (m+1:ℝ) ε (m+1:ℝ)
      (arrayContactWeight m (4*(m+1:ℝ))) x := by
  let l := arrayContactCutoff m x
  have hs (hl : l ≠ 0) : x ∈ arrayContactChart m := arrayContactCutoff_support m hx hl
  have hw : ENNReal.ofReal ((1/2:ℝ)*(4*x i.1 i.2+4*x j.1 j.2)*l) ≤
      arrayContactWeight m (4*(m+1:ℝ)) x := by
    by_cases hl : l=0
    · simp [hl]
    · rw [arrayContactWeight,indicator_of_mem (hs hl)]
      apply ENNReal.ofReal_le_ofReal
      have hi := (arrayContactChart_coordinate_bound m (hs hl) i).2
      have hj := (arrayContactChart_coordinate_bound m (hs hl) j).2
      have hb := arrayContactCutoff_bounds m x
      change 0 ≤ l ∧ l ≤ 1 at hb
      nlinarith
  have hsupport : l ≠ 0 →
      let p := twoCoordinateSplit i j hij
        ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)
      p.2 ∈ univ.pi (fun _ => Icc (-(m+1:ℝ)) (m+1:ℝ)) ∧
        p.1.2 ∈ Icc (0-(m+1:ℝ)) (0+(m+1:ℝ)) ∧
        p.1.1 ∈ Icc (-(m+1:ℝ)) (m+1:ℝ) := by
    intro hl
    dsimp only
    simp only [twoCoordinateSplit_array_fst,twoCoordinateSplit_array_snd,
      twoCoordinateSplit_array_rest,mem_univ_pi,zero_sub,zero_add]
    exact ⟨fun q => arrayContactChart_coordinate_bound m (hs hl) q.val,
      arrayContactChart_coordinate_bound m (hs hl) j,
      arrayContactChart_coordinate_bound m (hs hl) i⟩
  simpa only [twoCoordinateSplit_array_fst,twoCoordinateSplit_array_snd] using
    arrayNeighborCurvatureCost_dominates_halfCurvature i j hij (fun _ => 0)
      (-(m+1:ℝ)) (m+1:ℝ) (m+1:ℝ) ε (m+1:ℝ)
      (arrayContactWeight m (4*(m+1:ℝ))) x (4*x i.1 i.2+4*x j.1 j.2) l hw hsupport

/-- The real-valued half occupation is bounded by any pointwise nonnegative
curvature envelope. This remains valid when the Bochner integral is undefined. -/
theorem lintegral_half_curvature_le_of_domination
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z Q L : Time → Ω → ℝ) (F : ℝ → Ω → ℝ≥0∞) (ε : ℝ) (T : Time)
    (hQ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hL : ∀ᵐ ω ∂P, ∀ t, 0 ≤ L t ω)
    (hd : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ENNReal.ofReal ((1/2:ℝ)*softAbsoluteCurvature ε (Z r.toNNReal ω)*
        Q r.toNNReal ω*L r.toNNReal ω) ≤ F r ω) :
    (∫⁻ ω, ENNReal.ofReal ((1/2:ℝ)*∫ r in Ioc (0:ℝ) (T:ℝ),
      softAbsoluteCurvature ε (Z r.toNNReal ω)*Q r.toNNReal ω*L r.toNNReal ω) ∂P) ≤
    ∫⁻ ω, (∫⁻ r in Ioc (0:ℝ) (T:ℝ), F r ω) ∂P := by
  apply lintegral_mono_ae
  filter_upwards [hQ,hL,hd] with ω hq hl hdom
  let f : ℝ → ℝ := fun r => softAbsoluteCurvature ε (Z r.toNNReal ω)*
    Q r.toNNReal ω*L r.toNNReal ω
  have hfpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (T:ℝ))] f :=
    ae_of_all _ (fun r => mul_nonneg (mul_nonneg (softAbsoluteCurvature_nonneg _ _) (hq _)) (hl _))
  by_cases hfi : IntegrableOn f (Ioc (0:ℝ) (T:ℝ)) volume
  · calc
      _ = ∫⁻ r in Ioc (0:ℝ) (T:ℝ), ENNReal.ofReal ((1/2:ℝ)*f r) := by
        rw [← integral_const_mul]
        exact ofReal_integral_eq_lintegral_ofReal (hfi.const_mul (1/2:ℝ))
          (hfpos.mono (fun _ h => mul_nonneg (by norm_num) h))
      _ ≤ _ := lintegral_mono_ae (by simpa only [f,mul_assoc] using hdom)
  · have hz : (∫ r in Ioc (0:ℝ) (T:ℝ), f r) = 0 := integral_undef hfi
    change ENNReal.ofReal ((1/2:ℝ)*∫ r in Ioc (0:ℝ) (T:ℝ), f r) ≤ _
    rw [hz,mul_zero,ENNReal.ofReal_zero]
    exact zero_le

end MatrixBMDrift
