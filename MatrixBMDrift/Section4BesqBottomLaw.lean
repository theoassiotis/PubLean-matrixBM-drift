module

public import MatrixBMDrift.Section4BesqBottomBackward
public import MatrixBMDrift.Section4BesqBottomRow

/-! The explicit wide BESQ Markov law of an arbitrary supplied positive
continuous scalar SDE, in its original Brownian filtration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal

namespace MatrixBMDrift

private theorem contDiff_besqBackwardLaplace_space (ν u T s : ℝ) :
    ContDiff ℝ 2 (besqBackwardLaplace ν u T s) := by
  unfold besqBackwardLaplace
  fun_prop

private theorem measurable_inverseBesqWeight {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) :
    Measurable (fun y => (wideBesqWeight ν rate y)⁻¹) := by
  unfold wideBesqWeight
  exact ((contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal.piecewise
    measurableSet_Ici measurable_const).inv

private theorem inverseBesqWeight_of_nonneg {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    {y : ℝ} (hy : 0 ≤ y) :
    ((wideBesqWeight ν rate y)⁻¹).toReal = (besselPhi ν rate y)⁻¹ := by
  rw [ENNReal.toReal_inv, wideBesqWeight, ite_eq_left hy,
    ENNReal.toReal_ofReal (besselPhi_pos hν hr hy).le]

private theorem inverseBesqWeight_posfin {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (y : ℝ) : (wideBesqWeight ν rate y)⁻¹ ≠ 0 ∧ (wideBesqWeight ν rate y)⁻¹ ≠ ∞ := by
  by_cases hy : 0 ≤ y
  · rw [wideBesqWeight, ite_eq_left hy]
    exact ⟨ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top,
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (besselPhi_pos hν hr hy)).ne'⟩
  · simp [wideBesqWeight, hy]

private theorem inverseBesqWeight_bound {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (y : ℝ) : (wideBesqWeight ν rate y)⁻¹ ≤
      ENNReal.ofReal (max 1 ((besselPhi ν rate 0)⁻¹)) := by
  by_cases hy : 0 ≤ y
  · rw [wideBesqWeight, ite_eq_left hy,
      ← ENNReal.ofReal_inv_of_pos (besselPhi_pos hν hr hy)]
    exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (besselPhi_pos hν hr hy)
      (besselPhi_pos hν hr le_rfl)).2
        (besselPhi_monotone hν hr (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy hy)
        |>.trans (le_max_right _ _))
  · rw [wideBesqWeight, ite_eq_right hy, inv_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

private theorem finite_withDensity_inverseBesqWeight {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.withDensity (fun y => (wideBesqWeight ν rate y)⁻¹)) := by
  apply isFiniteMeasure_withDensity
  refine ne_of_lt ((lintegral_mono (inverseBesqWeight_bound hν hr)).trans_lt ?_)
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)

private theorem wideBesqTransition_withDensity_inverse {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) (hx : 0 ≤ x) (t : Time) :
    (wideBesqTransition ν rate hν t x).withDensity (fun y => (wideBesqWeight ν rate y)⁻¹) =
      ENNReal.ofReal (Real.exp (-(rate * (t : ℝ))) / besselPhi ν rate x) •
        besqTransition ν t x := by
  have := growthBesqKernel_finite hν rate t
  let w := wideBesqWeight ν rate
  have hw : Measurable w := by
    unfold w wideBesqWeight
    exact (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal.piecewise
      measurableSet_Ici measurable_const
  have hw0 (z : ℝ) : w z ≠ 0 := ENNReal.inv_ne_top.mp (inverseBesqWeight_posfin hν hr z).2
  have hwtop (z : ℝ) : w z ≠ ∞ := ENNReal.inv_ne_zero.mp (inverseBesqWeight_posfin hν hr z).1
  have hc : (besqGrowth rate t)⁻¹ / w x =
      ENNReal.ofReal (Real.exp (-(rate * (t : ℝ))) / besselPhi ν rate x) := by
    unfold besqGrowth w wideBesqWeight
    rw [ite_eq_left hx, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← Real.exp_neg, ← ENNReal.ofReal_div_of_pos (besselPhi_pos hν hr hx)]
  change ((InterlacingDiffusions.hTransform (growthBesqKernel ν rate t)
    (besqGrowth rate t) w x).withDensity fun y => (w y)⁻¹) = _
  rw [InterlacingDiffusions.hTransform, InterlacingDiffusions.weightedKernel,
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight hw hw _),
    growthBesqKernel_nonneg ν rate t hx]
  have he :
      (fun y : ℝ => (besqGrowth rate t)⁻¹ * w y / w x) =
        (((besqGrowth rate t)⁻¹ / w x) • w) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ac_rfl
  change (((besqTransition ν t x).withDensity
    (fun y : ℝ => (besqGrowth rate t)⁻¹ * w y / w x)).withDensity fun y => (w y)⁻¹) = _
  rw [he, withDensity_smul _ hw, withDensity_smul_measure,
    withDensity_inv_same hw (ae_of_all _ hw0) (ae_of_all _ hwtop), hc]

private theorem ae_nonneg_wideBesqTransition {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) (hx : 0 ≤ x) (t : Time) :
    ∀ᵐ y ∂wideBesqTransition ν rate hν t x, 0 ≤ y := by
  by_cases ht : t = 0
  · rw [ht, (wideBesqTransition_semigroup hν hr).1, Kernel.id_apply]
    rw [ae_dirac_eq]
    simpa using hx
  · rw [wideBesqTransition_apply_of_nonneg hν hr hx t (pos_iff_ne_zero.mpr ht), densityOn]
    exact ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono
        fun _ hy => hy.le).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

section SuppliedWide

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate) {X B : Time → Ω → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (hXa : StronglyAdapted ℱ X)
  (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, 0 < X t ω)
  (hSum : ∀ t, TendstoInMeasure P
    (itoSum (fun s ω => Real.sqrt (2*(2*X s ω))) B t) atTop
    (fun ω => X t ω-X 0 ω-(∫ r in (0 : ℝ)..(t : ℝ),
      wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) (X r.toNNReal ω))))

include hν hr hB hBa hind hXa hX hSum in
private theorem setIntegral_supplied_wideBesq_backward
    {u : ℝ} (hu : 0 ≤ u) (s t : Time) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let W := fun y => ((wideBesqWeight ν rate y)⁻¹).toReal
    (∫ ω in A, W (X (s+t) ω) * Real.exp (-u * X (s+t) ω) ∂P) =
      ∫ ω in A, Real.exp (-(rate * (t : ℝ))) * W (X s ω) *
        besqBackwardLaplace ν u t 0 (X s ω) ∂P := by
  let T := s+t
  let W := fun y => ((wideBesqWeight ν rate y)⁻¹).toReal
  let C : ℝ≥0 := ⟨Real.exp (rate * (T : ℝ)) / besselPhi ν rate 0,
    (div_pos (Real.exp_pos _) (besselPhi_pos hν hr le_rfl)).le⟩
  have hXc := hX.mono fun _ h => h.1
  have hXI := section4_wideBesq_localIto_of_itoSum hν hr hB ℱ hBa hind hXa hX hSum
  have h := section4_scalar_backward_positive hB ℱ hBa hind hXa hXc
    continuous_section4BesqNoise (section4_wideBesq_drift_path_continuous hν hr hX) hXI
    (hX.mono fun _ h => h.2) (wideBesqBackwardJets hν hr u T)
    (isOpen_wideBesqBackwardDomain u T) s T (le_add_of_nonneg_right t.coe_nonneg)
    (fun q hq y hy => ⟨zero_lt_one.trans_le (besqLaplaceDenom_one_le hu hq.2),hy⟩)
    (fun q hq y hy => by
      have hg := wideBesqBackwardJets_generator hν hr
        (zero_lt_one.trans_le (besqLaplaceDenom_one_le hu hq.2)) hy
      dsimp only [section4BesqNoise]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2*(2*y))]
      linear_combination hg)
    (fun q => by
      change Measurable (wideBesqBackwardLaplace ν rate u T q)
      unfold wideBesqBackwardLaplace
      exact measurable_const.mul ((contDiff_besqBackwardLaplace_space ν u T q).continuous.measurable.div
        (contDiff_besselPhi hν rate).continuous.measurable))
    C (fun q hq y hy => wideBesqBackwardLaplace_bound hν hr hu hq.2 hy) A hA
  have hPos (q : Time) : ∀ᵐ ω ∂P, 0 < X q ω := hX.mono fun _ h => h.2 q
  have hM (q : Time) := ((hXa q).mono (ℱ.le q)).measurable
  have hF {q : Time} (hq : q ≤ T) :
      Integrable (fun ω => wideBesqBackwardLaplace ν rate u T q (X q ω))
        P := by
    refine Integrable.of_bound ?_ (C : ℝ) ?_
    · have htest := (contDiff_besqBackwardLaplace_space ν u T q).continuous.measurable
      unfold wideBesqBackwardLaplace
      exact (measurable_const.mul ((htest.comp (hM q)).div
        ((contDiff_besselPhi hν rate).continuous.measurable.comp (hM q)))).aestronglyMeasurable
    · exact (hPos q).mono (fun ω hy => wideBesqBackwardLaplace_bound hν hr hu
        (by exact_mod_cast hq) hy)
  have he := h.2
  change (∫ ω in A, wideBesqBackwardLaplace ν rate u T T (X T ω) -
    wideBesqBackwardLaplace ν rate u T s (X s ω) ∂P) = 0 at he
  rw [integral_sub ((hF le_rfl).integrableOn (s := A))
    ((hF (le_add_of_nonneg_right t.coe_nonneg)).integrableOn (s := A)), sub_eq_zero] at he
  have h₁ : (fun ω => wideBesqBackwardLaplace ν rate u T T (X T ω)) =ᵐ[
      P.restrict A]
      (fun ω => Real.exp (rate * (T : ℝ)) * (W (X T ω) * Real.exp (-u * X T ω))) := by
    filter_upwards [ae_restrict_of_ae (hPos T)] with ω hω
    simp only [wideBesqBackwardLaplace, besqBackwardLaplace_terminal, W,
      inverseBesqWeight_of_nonneg hν hr hω.le]
    ring
  have h₂ : (fun ω => wideBesqBackwardLaplace ν rate u T s (X s ω)) =ᵐ[
      P.restrict A]
      (fun ω => Real.exp (rate * (T : ℝ)) * (Real.exp (-(rate * (t : ℝ))) * W (X s ω) *
        besqBackwardLaplace ν u t 0 (X s ω))) := by
    filter_upwards [ae_restrict_of_ae (hPos s)] with ω hω
    simp only [wideBesqBackwardLaplace, W, inverseBesqWeight_of_nonneg hν hr hω.le]
    change _ * (besqBackwardLaplace ν u ((s : ℝ)+(t : ℝ)) s _ / _) = _
    rw [besqBackwardLaplace_shift]
    have hex : Real.exp (rate * (T : ℝ)) * Real.exp (-(rate * (t : ℝ))) =
        Real.exp (rate * (s : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [T]
      ring
    rw [← mul_assoc, ← mul_assoc, hex]
    ring
  rw [integral_congr_ae h₁, integral_congr_ae h₂, integral_const_mul, integral_const_mul] at he
  exact (mul_left_cancel₀ (Real.exp_pos (rate * (T : ℝ))).ne' he)


include hν hr hB hBa hind hXa hX hSum in
/-- Exact conditional endpoint law of the original supplied scalar path. -/
theorem section4_supplied_wideBesq_restrict_map_eq_comp
    (s t : Time) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (X (s+t)) =
      wideBesqTransition ν rate hν t ∘ₘ (P.restrict A).map (X s) := by
  let P₀ := P.restrict A
  let μ := P₀.map (X (s+t))
  let η := wideBesqTransition ν rate hν t ∘ₘ P₀.map (X s)
  let W := fun y => (wideBesqWeight ν rate y)⁻¹
  let C := max 1 ((besselPhi ν rate 0)⁻¹)
  let := (wideBesqTransition_semigroup hν hr).2.1 t
  have hm (r : Time) := ((hXa r).mono (ℱ.le r)).measurable
  have hW : Measurable W := measurable_inverseBesqWeight hν rate
  have hW0 := ae_of_all (μ := μ) (fun y => (inverseBesqWeight_posfin hν hr y).1)
  have hWT := ae_of_all (μ := μ) (fun y => (inverseBesqWeight_posfin hν hr y).2)
  have hW0' := ae_of_all (μ := η) (fun y => (inverseBesqWeight_posfin hν hr y).1)
  have hWT' := ae_of_all (μ := η) (fun y => (inverseBesqWeight_posfin hν hr y).2)
  have hpos (r : Time) : ∀ᵐ ω ∂P₀, 0 ≤ X r ω := by
    apply ae_restrict_of_ae
    exact (hX.mono fun _ h => (h.2 r).le)
  have hmap (r : Time) : ∀ᵐ y ∂P₀.map (X r), 0 ≤ y :=
    (ae_map_iff (hm r).aemeasurable measurableSet_Ici).mpr (hpos r)
  have hμ : ∀ᵐ y ∂μ, 0 ≤ y := hmap (s+t)
  have hη : ∀ᵐ y ∂η, 0 ≤ y := Measure.ae_comp_of_ae_ae measurableSet_Ici
    ((hmap s).mono fun y hy => ae_nonneg_wideBesqTransition hν hr hy t)
  have : IsFiniteMeasure (μ.withDensity W) := finite_withDensity_inverseBesqWeight hν hr μ
  have : IsFiniteMeasure (η.withDensity W) := finite_withDensity_inverseBesqWeight hν hr η
  have heq : μ.withDensity W = η.withDensity W := by
    apply measure_eq_of_laplace_nonneg
      (hμ.filter_mono (withDensity_absolutelyContinuous μ W).ae_le)
      (hη.filter_mono (withDensity_absolutelyContinuous η W).ae_le)
    intro u hu
    let E₀ := fun y : ℝ => Real.exp (-u*y)
    let E₁ := besqBackwardLaplace ν u t 0
    let a := Real.exp (-(rate * (t : ℝ)))
    let f := fun y => (W y).toReal * E₀ y
    let g := fun y => a * (W y).toReal * E₁ y
    have ha : 0 < a := Real.exp_pos _
    have ha' : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr t.coe_nonneg))
    have hE₀ : Measurable E₀ := by dsimp [E₀]; fun_prop
    have hE₁ : Measurable E₁ := (contDiff_besqBackwardLaplace_space ν u t 0).continuous.measurable
    have hf : Measurable f := hW.ennreal_toReal.mul hE₀
    have hg : Measurable g := (measurable_const.mul hW.ennreal_toReal).mul hE₁
    have hC (z : ℝ) : (W z).toReal ≤ C := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (inverseBesqWeight_bound hν hr z)).trans_eq
        (ENNReal.toReal_ofReal (zero_le_one.trans (le_max_left _ _)))
    have hf0 (z : ℝ) : 0 ≤ f z := mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hg0 (z : ℝ) : 0 ≤ g z :=
      mul_nonneg (mul_nonneg ha.le ENNReal.toReal_nonneg) (besqBackwardLaplace_pos _ _ _ _ _).le
    have hfi : Integrable (fun ω => f (X (s+t) ω)) P₀ := by
      apply Integrable.of_bound (hf.comp (hm _)).aestronglyMeasurable C
      filter_upwards [hpos (s+t)] with ω hω
      change ‖f (X (s+t) ω)‖ ≤ C
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
      exact (mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hω))).trans (hC _)
    have hgi : Integrable (fun ω => g (X s ω)) P₀ := by
      apply Integrable.of_bound (hg.comp (hm _)).aestronglyMeasurable C
      filter_upwards [hpos s] with ω hω
      change ‖g (X s ω)‖ ≤ C
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
      exact (mul_le_of_le_one_right (mul_nonneg ha.le ENNReal.toReal_nonneg)
        (besqBackwardLaplace_le_one hν hu t.coe_nonneg hω)).trans
        ((mul_le_of_le_one_left ENNReal.toReal_nonneg ha').trans (hC _))
    have hμL : (∫⁻ y, ENNReal.ofReal (E₀ y) ∂μ.withDensity W) =
        ENNReal.ofReal (∫ ω, f (X (s+t) ω) ∂P₀) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hW hE₀.ennreal_ofReal]
      have hpoint (z : ℝ) : W z * ENNReal.ofReal (E₀ z) = ENNReal.ofReal (f z) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (inverseBesqWeight_posfin hν hr z).2]
      have hf' : (W * fun y => ENNReal.ofReal (E₀ y)) = (fun y => ENNReal.ofReal (f y)) :=
        funext hpoint
      rw [hf', lintegral_map hf.ennreal_ofReal (hm _)]
      exact (ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun ω => hf0 _)).symm
    have hηL : (∫⁻ y, ENNReal.ofReal (E₀ y) ∂η.withDensity W) =
        ENNReal.ofReal (∫ ω, g (X s ω) ∂P₀) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hW hE₀.ennreal_ofReal,
        Measure.lintegral_bind (wideBesqTransition ν rate hν t).aemeasurable
          (hW.mul hE₀.ennreal_ofReal).aemeasurable]
      have hpoint :
          (fun y => ∫⁻ z, (W * fun q => ENNReal.ofReal (E₀ q)) z
            ∂wideBesqTransition ν rate hν t y) =ᵐ[P₀.map (X s)]
          (fun y => ENNReal.ofReal (g y)) := by
        filter_upwards [hmap s] with y hy
        rw [← lintegral_withDensity_eq_lintegral_mul _ hW hE₀.ennreal_ofReal,
          wideBesqTransition_withDensity_inverse hν hr hy, lintegral_smul_measure,
          lintegral_besqTransition_laplace_all hν hy hu t,
          ← besqBackwardLaplace_initial hu t, smul_eq_mul,
          ← ENNReal.ofReal_mul (div_nonneg ha.le (besselPhi_pos hν hr hy).le)]
        congr 1
        simp only [g, a, W, E₁, inverseBesqWeight_of_nonneg hν hr hy, div_eq_mul_inv]
      rw [lintegral_congr_ae hpoint, lintegral_map hg.ennreal_ofReal (hm s)]
      exact (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun ω => hg0 _)).symm
    calc
      _ = ENNReal.ofReal (∫ ω, f (X (s+t) ω) ∂P₀) := hμL
      _ = ENNReal.ofReal (∫ ω, g (X s ω) ∂P₀) :=
        congrArg ENNReal.ofReal (setIntegral_supplied_wideBesq_backward hν hr hB ℱ hBa hind hXa hX hSum hu s t A hA)
      _ = _ := hηL.symm
  change μ = η
  rw [← withDensity_inv_same hW hW0 hWT, heq, withDensity_inv_same hW hW0' hWT']


include hν hr hB hBa hind hXa hX hSum in
/-- The supplied positive continuous wide BESQ solution has the explicit
transition law in the original Brownian filtration. -/
theorem section4_wideBesq_supplied_hasMarkovLawIn :
    HasMarkovLawIn P X (wideBesqMarkovSemigroup ν rate hν hr) (fun s => ℱ s) := by
  have hm (r : Time) := ((hXa r).mono (ℱ.le r)).measurable
  refine ⟨inferInstance,hm,?_⟩
  intro s t A D hA hD
  have h := congrArg (fun μ : Measure ℝ => μ D)
    (section4_supplied_wideBesq_restrict_map_eq_comp hν hr hB ℱ hBa hind hXa hX hSum s t A hA)
  rw [Measure.map_apply (hm (s+t)) hD,Measure.restrict_apply ((hm (s+t)) hD),
    Measure.bind_apply hD (wideBesqTransition ν rate hν t).aemeasurable,
    lintegral_map ((wideBesqTransition ν rate hν t).measurable_coe hD) (hm s)] at h
  simpa only [wideBesqMarkovSemigroup,inter_comm] using h

end SuppliedWide

/-- The scalar law above applies to the original bottom row of the supplied
finite reflected array, on the common Brownian filtration. -/
theorem section4BesqBottom_hasMarkovLawIn
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (ν : ℝ) (parameter : ℕ → ℝ) (hν : 0 ≤ ν) (hr : 0 ≤ parameter 0)
    (hReflected : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν)
        (gibbsRatePrefix parameter n)))
    (ℱ : Filtration Time mΩ) (hXa : StronglyAdapted ℱ X) (hWa : StronglyAdapted ℱ W)
    (hind : ∀ (j : Particle n) s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω j.1 j.2-W s ω j.1 j.2) inferInstance) (ℱ s) P) :
    HasMarkovLawIn P (section4BesqBottom X)
      (wideBesqMarkovSemigroup ν (parameter 0) hν hr) (fun s => ℱ s) := by
  let : IsProbabilityMeasure P := hReflected.1
  obtain ⟨hB,hX,hSum⟩ := section4BesqBottom_source hn P X W Kplus Kminus ν parameter hReflected
  have hWa' := section4BesqBottom_stronglyAdapted W hn ℱ hWa
  have hXa' := section4BesqBottom_stronglyAdapted X hn ℱ hXa
  have hind' : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => section4BesqBottom W t ω-section4BesqBottom W s ω)
        inferInstance) (ℱ s) P := by
    intro s t hst
    simp only [section4BesqBottom_apply W hn]
    exact hind (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) 0) s t hst
  exact section4_wideBesq_supplied_hasMarkovLawIn hν hr hB ℱ hWa' hind' hXa' hX hSum

/-- The same original bottom path, on its literal one-coordinate row carrier. -/
theorem section4BesqBottom_row_hasMarkovLawIn
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (ν : ℝ) (parameter : ℕ → ℝ) (hν : 0 ≤ ν) (hr : 0 ≤ parameter 0)
    (hReflected : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν)
        (gibbsRatePrefix parameter n)))
    (ℱ : Filtration Time mΩ) (hXa : StronglyAdapted ℱ X) (hWa : StronglyAdapted ℱ W)
    (hind : ∀ (j : Particle n) s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω j.1 j.2-W s ω j.1 j.2) inferInstance) (ℱ s) P) :
    HasMarkovLawIn P (halfArrayRowProcess X 0)
      (section4ScalarRowSemigroup (wideBesqMarkovSemigroup ν (parameter 0) hν hr)) (fun s => ℱ s) := by
  have hs := section4ScalarRowSemigroup_hasMarkovLawIn
    (section4BesqBottom_hasMarkovLawIn hn P X W Kplus Kminus ν parameter hν hr
      hReflected ℱ hXa hWa hind)
  have he : (fun t ω => section4ScalarRowEquiv.symm (section4BesqBottom X t ω)) =
      halfArrayRowProcess X 0 := by
    funext t ω i
    rw [section4ScalarRowEquiv_symm_apply]
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [he] at hs
  exact hs

end MatrixBMDrift
