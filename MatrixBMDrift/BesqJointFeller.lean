module

public import MatrixBMDrift.BesqSemigroup
public import MatrixBMDrift.BaseFellerTensor
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Joint weak continuity for the ordinary BESQ transition law of equation (2)
in arXiv:2107.05028v2. The actual negative-absorbing kernel is treated on the
closed nonnegative state space. A separately named Markov extension moves
negative starts deterministically to zero, yielding global joint continuity
and an exact receiver for the unchanged Section 3 Feller premise. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace MatrixBMDrift

/-- Joint continuity of the literal density at strictly positive times. -/
theorem continuous_besqDensity_posTime {ν : ℝ} (hν : 0 ≤ ν) (y : ℝ) :
    Continuous (fun p : {t : Time // 0 < t} × ℝ => besqDensity ν p.1.val p.2 y) := by
  unfold besqDensity
  have ht (p : {t : Time // 0 < t} × ℝ) : (p.1.val : ℝ) ≠ 0 :=
    ne_of_gt p.1.property
  have hc : Continuous (fun p : {t : Time // 0 < t} × ℝ => (p.1.val : ℝ)) := by fun_prop
  have hpow : Continuous (fun p : {t : Time // 0 < t} × ℝ => (y / (p.1.val : ℝ)) ^ ν) :=
    (Real.continuous_rpow_const hν).comp (continuous_const.div hc ht)
  have hseries : Continuous (fun p : {t : Time // 0 < t} × ℝ =>
      besselSeries ν (p.2 * y / (p.1.val : ℝ) ^ 2)) :=
    (contDiff_besselSeries hν).continuous.comp
      ((continuous_snd.mul continuous_const).div (hc.pow 2) (fun p => pow_ne_zero 2 (ht p)))
  have htwo : Continuous (fun p : {t : Time // 0 < t} × ℝ => 2 * (p.1.val : ℝ)) :=
    continuous_const.mul hc
  have htwo_ne (p : {t : Time // 0 < t} × ℝ) : 2 * (p.1.val : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (ht p)
  have he : Continuous (fun p : {t : Time // 0 < t} × ℝ =>
      Real.exp (-(p.2 + y) / (2 * (p.1.val : ℝ)))) :=
    Real.continuous_exp.comp ((continuous_snd.add continuous_const).neg.div htwo htwo_ne)
  exact (((htwo.inv₀ htwo_ne).mul hpow).mul he).mul hseries

/-- Normalized positive densities that vary pointwise continuously vary weakly
continuously. Fatou's lemma supplies the open-set half of Portmanteau. -/
theorem continuous_probabilityMeasure_withDensity {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (ρ : Measure ℝ) (d : X → ℝ → ℝ≥0∞)
    (hd : ∀ x, Measurable (d x)) (hc : ∀ y, Continuous (fun x => d x y))
    (q : X → ProbabilityMeasure ℝ) (hq : ∀ x, (q x : Measure ℝ) = ρ.withDensity (d x)) :
    Continuous q := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  simp only [Function.comp_apply, hq, withDensity_apply _ hG.measurableSet]
  calc
    (∫⁻ y in G, d x y ∂ρ) = ∫⁻ y in G, liminf (fun n => d (u n) y) atTop ∂ρ := by
      apply lintegral_congr
      intro y
      exact (((hc y).tendsto x).comp hu).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le (fun n => hd (u n))

/-- The exact ordinary BESQ density kernel is jointly weakly continuous for
strictly positive times and nonnegative starting states. -/
theorem besqTransition_scalarPositiveTimeJointFellerOn {ν : ℝ} (hν : 0 ≤ ν) :
    ScalarPositiveTimeJointFellerOn (fun t x => besqTransition ν t x) (Ici 0) := by
  let X := {t : Time // 0 < t} × Ici (0 : ℝ)
  let d (p : X) (y : ℝ) := ENNReal.ofReal (besqDensity ν p.1.val p.2.val y)
  have hd (p : X) : Measurable (d p) :=
    (continuous_besqDensity hν p.1.val p.2.val).measurable.ennreal_ofReal
  have hc (y : ℝ) : Continuous (fun p : X => d p y) :=
    (ENNReal.continuous_ofReal.comp (continuous_besqDensity_posTime hν y)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hp (p : X) : IsProbabilityMeasure ((volume.restrict (Ioi 0)).withDensity (d p)) :=
    isProbabilityMeasure_besqDensity hν p.2.property p.1.val p.1.property
  let q (p : X) : ProbabilityMeasure ℝ := ⟨(volume.restrict (Ioi 0)).withDensity (d p), hp p⟩
  have hweak := continuous_probabilityMeasure_withDensity (volume.restrict (Ioi 0)) d hd hc q (fun _ => rfl)
  intro f
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hweak
  convert h using 1
  funext p
  change (∫ y, f y ∂besqTransition ν p.1.val p.2.val) = _
  rw [besqTransition_apply_of_nonneg hν p.2.property p.1.val p.1.property]
  rfl

/-- The ordinary BESQ Laplace formula holds also at time zero, as a real integral. -/
theorem integral_besqTransition_laplace_all {ν x u : ℝ}
    (hν : 0 ≤ ν) (hx : 0 ≤ x) (hu : 0 ≤ u) (t : Time) :
    (∫ y, Real.exp (-u * y) ∂besqTransition ν t x) =
      (1 + 2 * (t : ℝ) * u)^(-ν - 1) *
        Real.exp (-x * u / (1 + 2 * (t : ℝ) * u)) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => Real.exp_nonneg _) (by fun_prop),
    lintegral_besqTransition_laplace_all hν hx hu t,
    ENNReal.toReal_ofReal (by positivity)]

/-- The explicit Laplace action is jointly continuous, including time zero. -/
theorem continuous_integral_besqTransition_laplace {ν u : ℝ}
    (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    Continuous (fun p : Time × Ici (0 : ℝ) =>
      ∫ y, Real.exp (-u * y) ∂besqTransition ν p.1 p.2.val) := by
  have heq (p : Time × Ici (0 : ℝ)) := integral_besqTransition_laplace_all hν p.2.property hu p.1
  simp_rw [heq]
  have hD : Continuous (fun p : Time × Ici (0 : ℝ) => 1 + 2 * (p.1 : ℝ) * u) := by fun_prop
  have hDpos (p : Time × Ici (0 : ℝ)) : 0 < 1 + 2 * (p.1 : ℝ) * u := by positivity
  have hp : Continuous (fun p : Time × Ici (0 : ℝ) => (1 + 2 * (p.1 : ℝ) * u)^(-ν - 1)) :=
    hD.rpow_const (fun p => Or.inl (hDpos p).ne')
  exact hp.mul (Real.continuous_exp.comp
    (((continuous_subtype_val.comp continuous_snd).neg.mul continuous_const).div hD
      (fun p => (hDpos p).ne')))

/-- A continuous injective open real probe detects weak convergence to a point
from convergence of its first two moments. -/
theorem tendsto_probabilityMeasure_dirac_of_probe {ι : Type*} {L : Filter ι}
    [L.IsCountablyGenerated] [L.NeBot] (μ : ι → ProbabilityMeasure ℝ)
    (μ₀ : ProbabilityMeasure ℝ) (x : ℝ) (hμ₀ : (μ₀ : Measure ℝ) = Measure.dirac x)
    (z : ℝ → ℝ) (hzopen : IsOpenMap z) (hzinj : Function.Injective z)
    (hzint : ∀ i, Integrable z (μ i : Measure ℝ))
    (hzsq : ∀ i, Integrable (fun y => z y ^ 2) (μ i : Measure ℝ))
    (h₁ : Tendsto (fun i => ∫ y, z y ∂(μ i : Measure ℝ)) L (𝓝 (z x)))
    (h₂ : Tendsto (fun i => ∫ y, z y ^ 2 ∂(μ i : Measure ℝ)) L (𝓝 (z x ^ 2))) :
    Tendsto μ L (𝓝 μ₀) := by
  let V (i : ι) := ∫ y, (z y - z x) ^ 2 ∂(μ i : Measure ℝ)
  have hVform (i : ι) : V i =
      (∫ y, z y ^ 2 ∂(μ i : Measure ℝ)) - (2 * z x) * (∫ y, z y ∂(μ i : Measure ℝ)) + z x ^ 2 := by
    have he (y : ℝ) : (z y - z x) ^ 2 = (z y ^ 2 - (2 * z x) * z y) + z x ^ 2 := by ring
    simp_rw [V, he]
    have hs : Integrable (fun y => z y ^ 2 - (2 * z x) * z y) (μ i : Measure ℝ) :=
      (hzsq i).sub ((hzint i).const_mul (2 * z x))
    rw [integral_add hs (integrable_const _),
      integral_sub (hzsq i) ((hzint i).const_mul (2 * z x)), integral_const_mul, integral_const]
    simp
  have hV : Tendsto V L (𝓝 0) := by
    change Tendsto (fun i => V i) L (𝓝 0)
    simp_rw [hVform]
    convert (h₂.sub (h₁.const_mul (2 * z x))).add_const (z x ^ 2) using 1
    ring_nf
  have hVi (i : ι) : Integrable (fun y => (z y - z x) ^ 2) (μ i : Measure ℝ) := by
    have h := ((hzsq i).sub ((hzint i).const_mul (2 * z x))).add (integrable_const (z x ^ 2))
    convert h using 1
    funext y
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hF
  by_cases hx : x ∈ F
  · simp only [hμ₀, Measure.real, Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_mem hx, Pi.one_apply, ENNReal.toReal_one]
    exact limsup_le_of_le
      (isCoboundedUnder_le_of_le L (fun _ => ENNReal.toReal_nonneg))
      (Eventually.of_forall fun i => (measureReal_mono (μ := (μ i : Measure ℝ)) (subset_univ F)).trans_eq (by simp))
  · have himg : z '' Fᶜ ∈ 𝓝 (z x) := hzopen.image_mem_nhds (hF.isOpen_compl.mem_nhds hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himg
    have hsubset : F ⊆ {y | ε ^ 2 ≤ (z y - z x) ^ 2} := by
      intro y hy
      have hdist : ε ≤ |z y - z x| := by
        by_contra h
        have hyball : z y ∈ Metric.ball (z x) ε := by
          simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge h
        obtain ⟨w, hw, heq⟩ := hball hyball
        exact hw ((hzinj heq) ▸ hy)
      change ε ^ 2 ≤ (z y - z x) ^ 2
      simpa only [sq_abs] using pow_le_pow_left₀ hε.le hdist 2
    have hupper (i : ι) : (μ i : Measure ℝ).real F ≤ V i / ε ^ 2 := by
      have hbound := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun y => sq_nonneg (z y - z x)) (hVi i) (ε ^ 2)
      apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg ε)).trans hbound
    have hzero : Tendsto (fun i => (μ i : Measure ℝ).real F) L (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun i => V i / ε ^ 2) L (𝓝 0) by simpa using hV.div_const (ε ^ 2))
      · exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg
      · exact Eventually.of_forall hupper
    calc
      limsup (fun i => (μ i : Measure ℝ).real F) L = 0 := hzero.limsup_eq
      _ ≤ (μ₀ : Measure ℝ).real F := ENNReal.toReal_nonneg

/-- Integrability of Laplace probes on the nonnegative BESQ state space. -/
theorem integrable_besqTransition_laplace {ν x u : ℝ} (hν : 0 ≤ ν)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (t : Time) :
    Integrable (fun y => Real.exp (-u * y)) (besqTransition ν t x) := by
  let := isMarkovKernel_besqTransition hν t
  apply Integrable.of_bound (C := 1) (by fun_prop)
  filter_upwards [ae_nonneg_besqTransition hν hx t] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hy)

/-- The actual BESQ transition, viewed as a probability measure. -/
noncomputable def besqProbabilityMeasure (ν : ℝ) (hν : 0 ≤ ν) (t : Time) (x : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨besqTransition ν t x, (isMarkovKernel_besqTransition hν t).isProbabilityMeasure x⟩

/-- Joint concentration at the zero-time diagonal, with the starting point also
varying through the closed nonnegative state space. -/
theorem continuousAt_besqProbabilityMeasure_zero {ν : ℝ} (hν : 0 ≤ ν)
    (x : Ici (0 : ℝ)) :
    ContinuousAt (fun p : Time × Ici (0 : ℝ) => besqProbabilityMeasure ν hν p.1 p.2.val) (0, x) := by
  let μ (p : Time × Ici (0 : ℝ)) := besqProbabilityMeasure ν hν p.1 p.2.val
  let z (y : ℝ) := Real.exp (-y)
  have hzsq (y : ℝ) : z y ^ 2 = Real.exp (-(2 : ℝ) * y) := by
    dsimp only [z]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  refine tendsto_probabilityMeasure_dirac_of_probe μ (μ (0, x)) x.val ?_ z ?_ ?_ ?_ ?_ ?_ ?_
  · change besqTransition ν 0 x.val = Measure.dirac x.val
    rw [besqTransition_zero, Kernel.id_apply]
  · exact Real.isOpenEmbedding_exp.isOpenMap.comp (isOpenMap_neg ℝ)
  · intro a b hab
    exact neg_injective (Real.exp_injective hab)
  · intro p
    simpa only [μ, besqProbabilityMeasure, ProbabilityMeasure.coe_mk, z, neg_mul, one_mul] using
      integrable_besqTransition_laplace hν p.2.property (u := 1) zero_le_one p.1
  · intro p
    simp_rw [hzsq]
    exact integrable_besqTransition_laplace hν p.2.property zero_le_two p.1
  · have h := (continuous_integral_besqTransition_laplace hν (u := 1) zero_le_one).tendsto (0, x)
    simpa only [μ, besqProbabilityMeasure, ProbabilityMeasure.coe_mk,
      besqTransition_zero, Kernel.id_apply, integral_dirac, neg_mul, one_mul, z] using h
  · have h := (continuous_integral_besqTransition_laplace hν (u := 2) zero_le_two).tendsto (0, x)
    simpa only [μ, besqProbabilityMeasure, ProbabilityMeasure.coe_mk, hzsq,
      besqTransition_zero, Kernel.id_apply, integral_dirac] using h

/-- Joint weak Feller continuity of the canonical ordinary BESQ kernel for all
nonnegative times and all nonnegative starts, including the boundary start zero. -/
theorem besqTransition_scalarJointFellerOn {ν : ℝ} (hν : 0 ≤ ν) :
    ScalarJointFellerOn (fun t x => besqTransition ν t x) (Ici 0) := by
  intro f
  let A (p : Time × Ici (0 : ℝ)) := ∫ y, f y ∂besqTransition ν p.1 p.2.val
  have hpositive : ContinuousOn A {p | 0 < p.1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g (p : {p : Time × Ici (0 : ℝ) // 0 < p.1}) :
        {t : Time // 0 < t} × Ici (0 : ℝ) := (⟨p.val.1, p.property⟩, p.val.2)
    have hg : Continuous g := by
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        exact continuous_fst.comp continuous_subtype_val
      · exact continuous_snd.comp continuous_subtype_val
    exact (besqTransition_scalarPositiveTimeJointFellerOn hν f).comp hg
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  by_cases ht : t = 0
  · subst t
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.comp
      (continuousAt_besqProbabilityMeasure_zero hν x)
  · exact hpositive.continuousAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : Time) < t from lt_of_le_of_ne (show (0 : Time) ≤ t by positivity) (Ne.symm ht)))

/-- Exact semigroup-facing form of the canonical closed-state-space result. -/
theorem besqMarkovSemigroup_scalarJointFellerOn {ν : ℝ} (hν : 0 ≤ ν) :
    ScalarJointFellerOn (fun t x => (besqMarkovSemigroup ν hν).kernel t x) (Ici 0) :=
  besqTransition_scalarJointFellerOn hν

/-- Tensorized joint weak continuity on closed nonnegative rows. -/
theorem continuous_besqIndependentTransitionAction {ν : ℝ} (hν : 0 ≤ ν) {n : ℕ}
    (F : Row n →ᵇ ℝ) :
    Continuous (fun p : Time × (Fin n → Ici (0 : ℝ)) =>
      InterlacingDiffusions.independentTransitionAction (fun t x => besqTransition ν t x)
        p.1 F (fun i => (p.2 i).val)) := by
  apply continuous_independentTransitionAction_interior _ _
    (besqTransition_scalarJointFellerOn hν) F
  intro t x _
  exact (isMarkovKernel_besqTransition hν t).isProbabilityMeasure x

/-- Probability-measure form of joint continuity on the closed state space. -/
theorem continuous_besqProbabilityMeasure {ν : ℝ} (hν : 0 ≤ ν) :
    Continuous (fun p : Time × Ici (0 : ℝ) => besqProbabilityMeasure ν hν p.1 p.2.val) :=
  ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    (besqTransition_scalarJointFellerOn hν)

/-- Exact interior receiver when the family's base transitions are the checked
ordinary BESQ semigroup. Equality of actual kernels is an explicit input. -/
theorem DiffusionFamily.baseIndependentJointFellerOnInterior_of_besq
    (D : DiffusionFamily) (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν)
    (hI : D.interval ⊆ Ici 0)
    (hQ : ∀ t x, x ∈ D.interval → (D.transitions 0).kernel t x = besqTransition ν t x) :
    D.BaseIndependentJointFellerOnInterior n := by
  apply D.baseIndependentJointFellerOnInterior_of_scalar n
  intro f
  have h := (besqTransition_scalarJointFellerOn hν f).comp
    (continuous_fst.prodMk (by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_snd :
      Continuous (fun p : Time × D.interval => (⟨p.2.val, hI p.2.property⟩ : Ici (0 : ℝ)))))
  convert h using 1
  funext p
  change (∫ y, f y ∂(D.transitions 0).kernel p.1 p.2.val) =
    ∫ y, f y ∂besqTransition ν p.1 p.2.val
  rw [hQ p.1 p.2.val p.2.property]

/-- Weakly continuous probability laws form a measurable kernel. -/
theorem measurable_measure_of_continuous_probabilityMeasure {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (q : X → ProbabilityMeasure ℝ) (hq : Continuous q) :
    Measurable (fun x => (q x : Measure ℝ)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := ℝ)) isPiSystem_isOpen
  intro G hG
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iff_le_liminf.mpr (fun x =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hq.tendsto x) hG)

/-- A continuous real-state extension: negative starts move with unit speed to
zero, then evolve by the ordinary BESQ kernel. -/
noncomputable def besqFellerProbabilityMeasure (ν : ℝ) (hν : 0 ≤ ν)
    (t : Time) (x : ℝ) : ProbabilityMeasure ℝ :=
  ((diracProba (min ((t : ℝ) + min x 0) 0)).prod
    (besqProbabilityMeasure ν hν (Real.toNNReal ((t : ℝ) + min x 0)) (max x 0))).map
      (fun p : ℝ × ℝ => p.1 + p.2)

theorem continuous_besqFellerProbabilityMeasure {ν : ℝ} (hν : 0 ≤ ν) :
    Continuous (fun p : Time × ℝ => besqFellerProbabilityMeasure ν hν p.1 p.2) := by
  have ht : Continuous (fun p : Time × ℝ => Real.toNNReal ((p.1 : ℝ) + min p.2 0)) := by fun_prop
  have hx : Continuous (fun p : Time × ℝ => (⟨max p.2 0, le_max_right _ _⟩ : Ici (0 : ℝ))) := by
    apply Continuous.subtype_mk
    fun_prop
  have hbesq := (continuous_besqProbabilityMeasure hν).comp (ht.prodMk hx)
  have hdirac : Continuous (fun p : Time × ℝ => diracProba (min ((p.1 : ℝ) + min p.2 0) 0)) :=
    continuous_diracProba.comp (by fun_prop)
  exact (ProbabilityMeasure.continuous_map (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1 + p.2))).comp
    (ProbabilityMeasure.continuous_prod.comp (hdirac.prodMk hbesq))

/-- The measurable kernel of the continuous extension. -/
noncomputable def besqFellerTransition (ν : ℝ) (hν : 0 ≤ ν) (t : Time) : Kernel ℝ ℝ where
  toFun x := (besqFellerProbabilityMeasure ν hν t x : Measure ℝ)
  measurable' := by
    have hpair : Continuous (fun x : ℝ => (t, x)) := continuous_const.prodMk continuous_id
    have hc := (continuous_besqFellerProbabilityMeasure hν).comp hpair
    exact measurable_measure_of_continuous_probabilityMeasure
      (fun x : ℝ => besqFellerProbabilityMeasure ν hν t x) hc

instance isMarkovKernel_besqFellerTransition {ν : ℝ} (hν : 0 ≤ ν) (t : Time) :
    IsMarkovKernel (besqFellerTransition ν hν t) where
  isProbabilityMeasure x := (besqFellerProbabilityMeasure ν hν t x).property

/-- Full real-state joint weak continuity for the separate entrance-delay extension. -/
theorem besqFellerTransition_scalarJointFeller {ν : ℝ} (hν : 0 ≤ ν) (f : ℝ →ᵇ ℝ) :
    Continuous (fun p : Time × ℝ => ∫ y, f y ∂besqFellerTransition ν hν p.1 p.2) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_besqFellerProbabilityMeasure hν)

private theorem besqFellerTransition_apply_eq_map {ν : ℝ} (hν : 0 ≤ ν) (t : Time) (x : ℝ) :
    besqFellerTransition ν hν t x =
      (besqTransition ν (Real.toNNReal ((t : ℝ) + min x 0)) (max x 0)).map
        (fun y => min ((t : ℝ) + min x 0) 0 + y) := by
  let := isMarkovKernel_besqTransition hν (Real.toNNReal ((t : ℝ) + min x 0))
  change ((Measure.dirac (min ((t : ℝ) + min x 0) 0)).prod
    (besqTransition ν (Real.toNNReal ((t : ℝ) + min x 0)) (max x 0))).map
      (fun p : ℝ × ℝ => p.1 + p.2) = _
  rw [Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The continuous extension agrees with the canonical ordinary kernel at every
nonnegative start and every time. -/
theorem besqFellerTransition_apply_of_nonneg {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (t : Time) :
    besqFellerTransition ν hν t x = besqTransition ν t x := by
  rw [besqFellerTransition_apply_eq_map]
  simp only [min_eq_right hx, add_zero, Real.toNNReal_coe, max_eq_left hx]
  rw [min_eq_right (show (0 : ℝ) ≤ (t : ℝ) from t.property)]
  simp

/-- Before reaching zero a negative start moves deterministically with unit speed. -/
theorem besqFellerTransition_apply_before_zero {ν x : ℝ} (hν : 0 ≤ ν) (hx : x ≤ 0)
    (t : Time) (htx : (t : ℝ) + x ≤ 0) :
    besqFellerTransition ν hν t x = Measure.dirac ((t : ℝ) + x) := by
  rw [besqFellerTransition_apply_eq_map]
  simp only [min_eq_left hx, max_eq_right hx, Real.toNNReal_of_nonpos htx,
    besqTransition_zero, Kernel.id_apply, min_eq_left htx, Measure.map_dirac, add_zero]

/-- After reaching zero, the extension evolves by BESQ from zero. -/
theorem besqFellerTransition_apply_after_zero {ν x : ℝ} (hν : 0 ≤ ν) (hx : x ≤ 0)
    (t : Time) (htx : 0 ≤ (t : ℝ) + x) :
    besqFellerTransition ν hν t x = besqTransition ν (Real.toNNReal ((t : ℝ) + x)) 0 := by
  rw [besqFellerTransition_apply_eq_map]
  simp only [min_eq_left hx, max_eq_right hx, min_eq_right htx, zero_add, Measure.map_id']

private theorem besqFellerTransition_bind_besq {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (s t : Time) :
    (besqTransition ν s x).bind (besqFellerTransition ν hν t) = besqTransition ν (s + t) x := by
  calc
    _ = (besqTransition ν s x).bind (besqTransition ν t) := by
      apply Measure.bind_congr_right
      exact (ae_nonneg_besqTransition hν hx s).mono
        (fun y hy => besqFellerTransition_apply_of_nonneg hν hy t)
    _ = _ := by
      rw [← Kernel.comp_apply, ← besqTransition_add hν]

/-- Identity at time zero for the separate continuous extension. -/
theorem besqFellerTransition_zero {ν : ℝ} (hν : 0 ≤ ν) :
    besqFellerTransition ν hν 0 = Kernel.id := by
  apply Kernel.ext
  intro x
  by_cases hx : 0 ≤ x
  · rw [besqFellerTransition_apply_of_nonneg hν hx, besqTransition_zero]
  · rw [besqFellerTransition_apply_before_zero hν (le_of_not_ge hx) 0 (by simpa using le_of_not_ge hx)]
    simp [Kernel.id_apply]

/-- Chapman--Kolmogorov for deterministic motion from negative states followed
by the ordinary BESQ evolution after the entrance time. -/
theorem besqFellerTransition_add {ν : ℝ} (hν : 0 ≤ ν) (s t : Time) :
    besqFellerTransition ν hν (s + t) =
      (besqFellerTransition ν hν t).comp (besqFellerTransition ν hν s) := by
  apply Kernel.ext
  intro x
  rw [Kernel.comp_apply]
  by_cases hx : 0 ≤ x
  · rw [besqFellerTransition_apply_of_nonneg hν hx,
      besqFellerTransition_apply_of_nonneg hν hx, besqFellerTransition_bind_besq hν hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    by_cases hs : (s : ℝ) + x ≤ 0
    · rw [besqFellerTransition_apply_before_zero hν hx' s hs,
        Measure.dirac_bind (Kernel.measurable _)]
      by_cases hst : ((s + t : Time) : ℝ) + x ≤ 0
      · rw [besqFellerTransition_apply_before_zero hν hx' (s+t) hst,
          besqFellerTransition_apply_before_zero hν hs t (by
            simp only [NNReal.coe_add] at hst
            linarith)]
        congr 1
        simp only [NNReal.coe_add]
        ring
      · have hst' : 0 ≤ ((s + t : Time) : ℝ) + x := le_of_not_ge hst
        rw [besqFellerTransition_apply_after_zero hν hx' (s+t) hst',
          besqFellerTransition_apply_after_zero hν hs t (by
            have h := hst'
            simp only [NNReal.coe_add] at h
            linarith)]
        congr 2
        simp only [NNReal.coe_add]
        congr 1
        ring
    · have hs' : 0 ≤ (s : ℝ) + x := le_of_not_ge hs
      have hst : 0 ≤ ((s + t : Time) : ℝ) + x := by
        simp only [NNReal.coe_add]
        linarith [t.property]
      rw [besqFellerTransition_apply_after_zero hν hx' s hs',
        besqFellerTransition_bind_besq hν (le_refl 0),
        besqFellerTransition_apply_after_zero hν hx' (s+t) hst]
      have htime : Real.toNNReal (((s + t : Time) : ℝ) + x) =
          Real.toNNReal ((s : ℝ) + x) + t := by
        apply NNReal.eq
        simp only [NNReal.coe_add] at hst ⊢
        rw [Real.coe_toNNReal _ hst, Real.coe_toNNReal _ hs']
        ring
      rw [htime]

/-- A genuine Markov semigroup with globally jointly Feller kernels, agreeing
with the canonical BESQ semigroup on all nonnegative starts. -/
noncomputable def besqFellerMarkovSemigroup (ν : ℝ) (hν : 0 ≤ ν) : MarkovSemigroup ℝ where
  kernel := besqFellerTransition ν hν
  isMarkov := isMarkovKernel_besqFellerTransition hν
  zero := besqFellerTransition_zero hν
  add := besqFellerTransition_add hν

/-- Exact semigroup-facing global joint continuity of the separate extension. -/
theorem besqFellerMarkovSemigroup_scalarJointFeller {ν : ℝ} (hν : 0 ≤ ν) (f : ℝ →ᵇ ℝ) :
    Continuous (fun p : Time × ℝ =>
      ∫ y, f y ∂(besqFellerMarkovSemigroup ν hν).kernel p.1 p.2) :=
  besqFellerTransition_scalarJointFeller hν f

/-- Replace only the zero-rate semigroup by the continuous real-state BESQ
extension. Scalar paths, source coefficients, and densities remain literal data. -/
noncomputable def DiffusionFamily.withBesqFellerBase (D : DiffusionFamily)
    (ν : ℝ) (hν : 0 ≤ ν) : DiffusionFamily :=
  { D with transitions := Function.update D.transitions 0 (besqFellerMarkovSemigroup ν hν) }

/-- Exact global receiver for the unchanged Section 3 joint-Feller premise. -/
theorem DiffusionFamily.withBesqFellerBase_baseIndependentJointFeller
    (D : DiffusionFamily) (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    (D.withBesqFellerBase ν hν).BaseIndependentJointFeller n := by
  apply DiffusionFamily.baseIndependentJointFeller_of_scalar
  intro f
  simpa only [DiffusionFamily.withBesqFellerBase, Function.update_self,
    besqFellerMarkovSemigroup] using besqFellerTransition_scalarJointFeller hν f

/-- The same receiver applies to an already chosen family whose base kernel
is exactly the continuous BESQ extension. -/
theorem DiffusionFamily.baseIndependentJointFeller_of_besqFellerTransition
    (D : DiffusionFamily) (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν)
    (hQ : ∀ t x, (D.transitions 0).kernel t x = besqFellerTransition ν hν t x) :
    D.BaseIndependentJointFeller n := by
  apply D.baseIndependentJointFeller_of_scalar n
  intro f
  have heq : (fun p : Time × ℝ => ∫ y, f y ∂(D.transitions 0).kernel p.1 p.2) =
      (fun p : Time × ℝ => ∫ y, f y ∂besqFellerTransition ν hν p.1 p.2) := by
    funext p
    rw [hQ]
  rw [heq]
  exact besqFellerTransition_scalarJointFeller hν f

/-- Markov laws are unchanged when kernels agree on all states actually visited. -/
theorem HasMarkovLaw.congr_kernel_on {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : Time → Ω → E} {Q Q' : MarkovSemigroup E} {I : Set E}
    (h : HasMarkovLaw P X Q) (hstay : ∀ s, ∀ᵐ ω ∂P, X s ω ∈ I)
    (hQ : ∀ t x, x ∈ I → Q.kernel t x = Q'.kernel t x) :
    HasMarkovLaw P X Q' := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro s t A B hA hB
  rw [h.2.2 s t A B hA hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (hstay s)] with ω hω
  rw [hQ t (X s ω) hω]

/-- Replacing the exterior zero-rate extension preserves admissibility at zero
when the actual base kernel is identified with BESQ on the interior. -/
theorem DiffusionFamily.withBesqFellerBase_isAdmissibleAt_zero
    (D : DiffusionFamily) {ν : ℝ} (hν : 0 ≤ ν) (hI : D.interval ⊆ Ici 0)
    (hQ : ∀ t x, x ∈ D.interval → (D.transitions 0).kernel t x = besqTransition ν t x)
    (hD : D.IsAdmissibleAt 0) :
    (D.withBesqFellerBase ν hν).IsAdmissibleAt 0 := by
  rcases hD with ⟨hc, hpos, hψ, hpaths⟩
  refine ⟨hc, hpos, hψ, ?_⟩
  intro x hx
  obtain ⟨hstay, hm, hmp, hd⟩ := hpaths x hx
  refine ⟨hstay, ?_, hmp, ?_⟩
  · apply hm.congr_kernel_on (I := D.interval) (fun s => hstay.mono fun w hw => hw.2 s)
    intro t y hy
    change (D.transitions 0).kernel t y =
      ((Function.update D.transitions 0 (besqFellerMarkovSemigroup ν hν)) 0).kernel t y
    rw [Function.update_self]
    exact (hQ t y hy).trans (besqFellerTransition_apply_of_nonneg hν (hI hy) t).symm
  · intro t ht
    have h := hd t ht
    change HasDensityOn
      (((Function.update D.transitions 0 (besqFellerMarkovSemigroup ν hν)) 0).kernel t x)
      volume D.interval _
    rw [Function.update_self]
    change HasDensityOn (besqFellerTransition ν hν t x) volume D.interval _
    rw [besqFellerTransition_apply_of_nonneg hν (hI hx), ← hQ t x hx]
    exact h

/-- All admissibility hypotheses survive the continuous exterior extension;
the only identification input concerns the original base kernel on the interior. -/
theorem DiffusionFamily.withBesqFellerBase_isAdmissible
    (D : DiffusionFamily) {ν : ℝ} (hν : 0 ≤ ν) (hI : D.interval ⊆ Ici 0)
    (hQ : ∀ t x, x ∈ D.interval → (D.transitions 0).kernel t x = besqTransition ν t x)
    (hD : D.IsAdmissible) :
    (D.withBesqFellerBase ν hν).IsAdmissible := by
  refine ⟨hD.1, ?_⟩
  intro rate hrate
  by_cases hr : rate = 0
  · subst rate
    exact D.withBesqFellerBase_isAdmissibleAt_zero hν hI hQ (hD.2 0 le_rfl)
  · simpa only [DiffusionFamily.IsAdmissibleAt, DiffusionFamily.withBesqFellerBase,
      DiffusionFamily.interval, Function.update_of_ne hr] using hD.2 rate hrate

end MatrixBMDrift
