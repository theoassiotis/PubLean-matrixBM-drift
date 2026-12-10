module
public import MatrixBMDrift.Section4LocalTimeArrayInduction
public import MatrixBMDrift.Section4LocalTimeCurvatureTransfer

/-! # A concrete compact-cutoff step of the neighboring-regulator induction -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- A compact scalar-split support condition and a bounded bracket/cutoff
weight give the exact pointwise domination used by the induction bridge. -/
theorem arrayNeighborCurvatureCost_dominates_halfCurvature
    {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (wall : ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ)
    (a b R ε δ : ℝ) (w : HalfArray n → ℝ≥0∞) (x : HalfArray n) (Q l : ℝ)
    (hWeight : ENNReal.ofReal ((1/2:ℝ)*Q*l) ≤ w x)
    (hSupport : l ≠ 0 →
      let p := twoCoordinateSplit i j hij
        ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)
      p.2 ∈ univ.pi (fun _ => Icc (-R) R) ∧
        p.1.2 ∈ Icc (wall p.2-δ) (wall p.2+δ) ∧ p.1.1 ∈ Icc a b) :
    let p := twoCoordinateSplit i j hij
      ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)
    ENNReal.ofReal ((1/2:ℝ)*softAbsoluteCurvature ε (p.1.1-p.1.2)*Q*l) ≤
      arrayNeighborCurvatureCost i j hij wall a b R ε δ w x := by
  dsimp only
  by_cases hl : l = 0
  · simp only [hl,mul_zero,ENNReal.ofReal_zero,zero_le]
  · unfold arrayNeighborCurvatureCost neighborCurvatureTest
    rw [ite_eq_left (hSupport hl),mul_one]
    have he : (1/2:ℝ)*softAbsoluteCurvature ε
        (((twoCoordinateSplit i j hij)
          ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)).1.1-
          ((twoCoordinateSplit i j hij)
          ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)).1.2)*Q*l =
      softAbsoluteCurvature ε
        (((twoCoordinateSplit i j hij)
          ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)).1.1-
          ((twoCoordinateSplit i j hij)
          ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)).1.2)*((1/2:ℝ)*Q*l) := by ring
    rw [he,ENNReal.ofReal_mul (softAbsoluteCurvature_nonneg _ _)]
    exact mul_le_mul' le_rfl hWeight

/-- The verified array occupation estimate, together with literal pointwise
cutoff domination, makes the actual limiting regulator avoid the chosen zero
face. The cumulative curvature premise is supplied by the checked own-gap
limits; it is not a regulator-null or law-identification assumption. -/
theorem ae_neighbor_contact_null_of_array_curvature_domination
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Time → Ω → HalfArray n) (i j : Particle n) (hij : i ≠ j)
    (wall : ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ)
    (a b R B : ℝ) (w : HalfArray n → ℝ≥0∞) (C₀ : ℝ≥0) (T : Time)
    (Z Q G : Time → Ω → ℝ) (K : Ω → StieltjesFunction Time)
    (hZm : ∀ t, AEStronglyMeasurable (Z t) P) (hQm : ∀ t, AEStronglyMeasurable (Q t) P)
    (hGm : ∀ t, AEStronglyMeasurable (G t) P)
    (hKm : ∀ t, AEStronglyMeasurable (fun ω => K ω t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (K ω))
    (hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hcurv : ∀ t, TendstoInMeasure P
      (fun (m : ℕ) ω => (1/2:ℝ)*curvatureIntegral Z Q (fun _ => t) (1/(m+1:ℝ)) ω)
      atTop (fun ω => K ω t))
    (L : ℕ → Time → Ω → ℝ)
    (hLm : ∀ d t, AEStronglyMeasurable (L d t) P)
    (hLc : ∀ d, ∀ᵐ ω ∂P, Continuous (fun t => L d t ω))
    (hLpos : ∀ d, ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ L d t ω)
    (hLone : ∀ d, ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, G t ω=0 → 1 ≤ L d t ω)
    (hDom : ∀ d m : ℕ, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ENNReal.ofReal ((1/2:ℝ)*softAbsoluteCurvature (1/(m+1:ℝ)) (Z r.toNNReal ω)*
        Q r.toNNReal ω*L d r.toNNReal ω) ≤
        arrayNeighborCurvatureCost i j hij wall a b R (1/(m+1:ℝ)) (1/(d+1:ℝ)) w (X r.toNNReal ω))
    (hCostBound : ∀ d m : ℕ,
      (∫⁻ ω, (∫⁻ r in Ioc (0:ℝ) (T:ℝ),
        arrayNeighborCurvatureCost i j hij wall a b R (1/(m+1:ℝ)) (1/(d+1:ℝ)) w
          (X r.toNNReal ω)) ∂P) ≤
        (ENNReal.ofReal (4*(C₀:ℝ)*B*(1/(d+1:ℝ))) *
          ENNReal.ofReal (max 1 (2*R)) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)}) *
          ENNReal.ofReal (T:ℝ)) :
    ∀ᵐ ω ∂P, ((K ω).measure.restrict (Icc 0 T)) {t | G t ω=0} = 0 := by
  let C : ℕ → ℝ≥0∞ := fun d =>
    (ENNReal.ofReal (4*(C₀:ℝ)*B*(1/(d+1:ℝ))) *
      ENNReal.ofReal (max 1 (2*R)) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)}) *
      ENNReal.ofReal (T:ℝ)
  have hC : Tendsto C atTop (𝓝 0) := by
    have hReal : Tendsto (fun d : ℕ => 4*(C₀:ℝ)*B*(1/(d+1:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun d : ℕ => (4*(C₀:ℝ)*B)*(1/(d+1:ℝ))) atTop (𝓝 ((4*(C₀:ℝ)*B)*0)))
    have hFirst := ENNReal.continuous_ofReal.tendsto 0 |>.comp hReal
    have hPow : ENNReal.ofReal (max 1 (2*R)) ^
        Fintype.card {k : Particle n // ¬(k=i ∨ k=j)} ≠ ⊤ := by finiteness
    simpa only [C,Function.comp_apply,ENNReal.ofReal_zero,zero_mul] using
      (ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const hFirst (Or.inr hPow))
        (Or.inr ENNReal.ofReal_ne_top))
  apply ae_neighbor_contact_null_of_actual_curvature P Z Q G K T hZm hQm hGm hKm
    hZc hQc hGc hKc hQpos hcurv L hLm hLc hLpos hLone C hC
  intro d m
  apply le_trans (lintegral_mono_ae _) (hCostBound d m)
  filter_upwards [hQpos,hLpos d,hDom d m] with ω hq hl hd
  let f : ℝ → ℝ := fun r => softAbsoluteCurvature (1/(m+1:ℝ)) (Z r.toNNReal ω)*
    Q r.toNNReal ω*L d r.toNNReal ω
  have hfpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (T:ℝ))] f := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact mul_nonneg (mul_nonneg (softAbsoluteCurvature_nonneg _ _) (hq _))
      (hl _ ⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr hr.2⟩)
  by_cases hfi : IntegrableOn f (Ioc (0:ℝ) (T:ℝ)) volume
  · calc
      _ = ∫⁻ r in Ioc (0:ℝ) (T:ℝ), ENNReal.ofReal ((1/2:ℝ)*f r) := by
        rw [← integral_const_mul]
        exact ofReal_integral_eq_lintegral_ofReal (hfi.const_mul (1/2:ℝ))
          (hfpos.mono (fun _ h => mul_nonneg (by norm_num) h))
      _ ≤ _ := lintegral_mono_ae (by
        simpa only [f,mul_assoc] using hd)
  · have hz : (∫ r in Ioc (0:ℝ) (T:ℝ), f r) = 0 := integral_undef hfi
    change ENNReal.ofReal ((1/2:ℝ)*∫ r in Ioc (0:ℝ) (T:ℝ), f r) ≤ _
    rw [hz,mul_zero,ENNReal.ofReal_zero]
    exact zero_le

end MatrixBMDrift
