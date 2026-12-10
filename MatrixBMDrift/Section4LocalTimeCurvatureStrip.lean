module

public import InterlacingDiffusions.Analysis.VandermondeContactCurvature
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import MatrixBMDrift.GibbsReferenceDisintegration






@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open LaguerreGeneral.Internal InterlacingDiffusions

namespace MatrixBMDrift

/-- The actual general Gibbs density is bounded uniformly over every
compact chart contained in the positive, strictly ordered row carrier.
The bound also controls variation of the fixed top label on that chart. -/
theorem gibbsDensity_bounded_on_compact_carrier {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (K : Set (HalfArray n)) (hK : IsCompact K) (hCarrier : ∀ x ∈ K, InHalfArray x) :
    ∃ C : ℝ≥0, ∀ x ∈ K, |gibbsDensity hn D.a D.b D.eigenfunction rate x| ≤ C := by
  let e (x : K) : {x : HalfArray n // InHalfArray x} := ⟨x.val,hCarrier x.val x.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc := (continuous_gibbsDensity_on_carrier hn D hI hcoef hzero hentrance rate
    hrate hr0 hrD).comp he
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (univ : Set K)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨max C 0,le_max_right _ _⟩,fun x hx => ?_⟩
  exact (hC ⟨x,hx⟩ (mem_univ _)).trans (le_max_left _ _)

/-- The actual square-root smoothing has uniformly bounded nonnegative
curvature mass on every closed interval. -/
theorem lintegral_softAbsoluteCurvature_shift_le_two {a b ε : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (wall : ℝ) :
    (∫⁻ z in Icc a b, ENNReal.ofReal (softAbsoluteCurvature ε (z-wall))) ≤ 2 := by
  have hc : Continuous (fun z => softAbsoluteCurvature ε (z-wall)) :=
    (continuous_softAbsoluteCurvature ε hε).comp (continuous_id.sub continuous_const)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
    (ae_of_all _ fun _ => softAbsoluteCurvature_nonneg _ _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact (ENNReal.ofReal_le_ofReal
    (integral_softAbsoluteCurvature_shift_le_two ε wall a b hε)).trans_eq (by norm_num)

/-- A density bounded by `C` on a compact chart gives an `O(δ)` bound for
a neighboring gap strip weighted by the other gap's actual curvature,
uniformly in the positive smoothing scale `ε`. -/
theorem lintegral_neighbor_strip_curvature_le
    {a b ε δ C wall : ℝ} (hab : a ≤ b) (hε : 0 < ε) (_hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (ρ : ℝ × ℝ → ℝ≥0∞)
    (hρ : ∀ y ∈ Icc (wall-δ) (wall+δ), ∀ z ∈ Icc a b,
      ρ (z,y) ≤ ENNReal.ofReal C) :
    (∫⁻ y in Icc (wall-δ) (wall+δ), ∫⁻ z in Icc a b,
      ENNReal.ofReal (softAbsoluteCurvature ε (z-y)) * ρ (z,y)) ≤
        ENNReal.ofReal (4*C*δ) := by
  have hInner (y : ℝ) (hy : y ∈ Icc (wall-δ) (wall+δ)) :
      (∫⁻ z in Icc a b, ENNReal.ofReal (softAbsoluteCurvature ε (z-y)) * ρ (z,y)) ≤
        2 * ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ z in Icc a b,
          ENNReal.ofReal (softAbsoluteCurvature ε (z-y)) * ENNReal.ofReal C := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with z hz
        exact mul_le_mul' le_rfl (hρ y hy z hz)
      _ = (∫⁻ z in Icc a b, ENNReal.ofReal (softAbsoluteCurvature ε (z-y))) *
          ENNReal.ofReal C := by
        have hm : Measurable (fun z => ENNReal.ofReal (softAbsoluteCurvature ε (z-y))) :=
          (((continuous_softAbsoluteCurvature ε hε).comp
            (continuous_id.sub continuous_const)).measurable.ennreal_ofReal)
        exact lintegral_mul_const _ hm
      _ ≤ _ := mul_le_mul' (lintegral_softAbsoluteCurvature_shift_le_two hab hε y) le_rfl
  calc
    _ ≤ ∫⁻ _y in Icc (wall-δ) (wall+δ), 2 * ENNReal.ofReal C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
      exact hInner y hy
    _ = ENNReal.ofReal (4*C*δ) := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      have hlen : wall+δ-(wall-δ) = 2*δ := by ring
      rw [hlen, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hC)]
      congr 1
      ring

end MatrixBMDrift
