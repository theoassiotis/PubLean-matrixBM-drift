module

public import MatrixBMDrift.BesqConditioning
public import MatrixBMDrift.BesqJointFeller
import MatrixBMDrift.Section3Theorem

/-! Exact Section 3 BESQ consumers. The ordinary Feller input and asymptotic
ordering follow from the actual scalar transition densities on strictly
positive starts. No entrance law at start zero is inferred here. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift

/-- The actual ordinary BESQ base kernel is already fixed on the interior by
admissibility and the literal source density, including its value at time zero. -/
theorem DiffusionFamily.IsAdmissibleAt.base_kernel_eq_besq {D : DiffusionFamily}
    (h0 : D.IsAdmissibleAt 0) {ν : ℝ} (hν : 0 ≤ ν)
    (hI : D.interval = Ioi 0) (hp : D.p = besqDensity ν)
    (t : Time) {x : ℝ} (hx : x ∈ D.interval) :
    (D.transitions 0).kernel t x = besqTransition ν t x := by
  by_cases ht : t = 0
  · subst t
    rw [(D.transitions 0).zero, besqTransition_zero]
  · have ht' : 0 < t := lt_of_le_of_ne (by positivity) (Ne.symm ht)
    have hx' : 0 ≤ x := (hI ▸ hx).le
    have hd := (h0.base_hasDensityOn hx ht').2.2
    rw [hI, hp] at hd
    exact hd.trans (besqTransition_apply_of_nonneg hν hx' t ht').symm

/-- Every admissible wide transition on an actual interior start is the
checked normalized wide BESQ transition, without a start-zero path premise. -/
theorem DiffusionFamily.IsAdmissibleAt.kernel_eq_wideBesq {D : DiffusionFamily}
    {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hD : D.IsAdmissibleAt rate) (hI : D.interval = Ioi 0)
    (hp : D.p = besqDensity ν) (hψ : D.eigenfunction = besselPhi ν)
    (t : Time) {x : ℝ} (hx : x ∈ D.interval) :
    (D.transitions rate).kernel t x = (wideBesqMarkovSemigroup ν rate hν hrate).kernel t x := by
  by_cases ht : t = 0
  · subst t
    rw [(D.transitions rate).zero, (wideBesqMarkovSemigroup ν rate hν hrate).zero]
  · have ht' : 0 < t := lt_of_le_of_ne (by positivity) (Ne.symm ht)
    have hx' : 0 ≤ x := (hI ▸ hx).le
    have hd := ((hD.2.2.2 x hx).2.2.2 t ht').2.2
    rw [hI, hp, hψ] at hd
    exact hd.trans (wideBesqMarkovSemigroup_hasDensity hν hrate hx' t ht').2.2.symm

/-- Positive-time wide BESQ marginals suffice for pairwise asymptotic ordering.
This makes no assertion about existence of a boundary-start path law. -/
theorem tendsto_ordered_pair_of_wideBesq_marginals {ν rate₁ rate₂ x₁ x₂ : ℝ}
    (hν : 0 ≤ ν) (h₀ : 0 ≤ rate₁) (hr : rate₁ < rate₂)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (P R : Measure RealPath) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hmap₁ : ∀ t : Time, 0 < t → P.map (fun w => w.val t) =
      (wideBesqMarkovSemigroup ν rate₁ hν h₀).kernel t x₁)
    (hmap₂ : ∀ t : Time, 0 < t → R.map (fun w => w.val t) =
      (wideBesqMarkovSemigroup ν rate₂ hν (h₀.trans hr.le)).kernel t x₂) :
    Tendsto (fun t : Time => (P.prod R) {w | w.1.val t < w.2.val t}) atTop (𝓝 1) := by
  have h₀₂ := h₀.trans hr.le
  let a₁ := Real.exp (-(2 * rate₁))
  let a₂ := Real.exp (-(2 * rate₂))
  have ha : a₂ < a₁ := Real.exp_lt_exp.mpr (by linarith)
  let ε := (a₁ - a₂) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr ha)
  let g (t : Time) (y : ℝ) := Real.exp (-(y / (t : ℝ) ^ 2))
  let E₁ (t : Time) := {y | ε ≤ |g t y - a₁|}
  let E₂ (t : Time) := {y | ε ≤ |g t y - a₂|}
  let A (t : Time) := {w : RealPath × RealPath | w.1.val t < w.2.val t}
  have hEval (t : Time) : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hMeas₁ t : MeasurableSet (E₁ t) := by
    unfold E₁ g
    exact measurableSet_le measurable_const (by fun_prop)
  have hMeas₂ t : MeasurableSet (E₂ t) := by
    unfold E₂ g
    exact measurableSet_le measurable_const (by fun_prop)
  have hA t : MeasurableSet (A t) :=
    measurableSet_lt ((hEval t).comp measurable_fst) ((hEval t).comp measurable_snd)
  have hb₁ t (ht : 0 < t) : (P.prod R) ((fun w : RealPath × RealPath => w.1.val t) ⁻¹' E₁ t) =
      (wideBesqMarkovSemigroup ν rate₁ hν h₀).kernel t x₁ (E₁ t) := by
    rw [show (fun w : RealPath × RealPath => w.1.val t) = (fun w : RealPath => w.val t) ∘ Prod.fst from rfl,
      preimage_comp, ← Measure.map_apply measurable_fst ((hEval t) (hMeas₁ t)),
      Measure.map_fst_prod, measure_univ, one_smul, ← Measure.map_apply (hEval t) (hMeas₁ t),
      hmap₁ t ht]
  have hb₂ t (ht : 0 < t) : (P.prod R) ((fun w : RealPath × RealPath => w.2.val t) ⁻¹' E₂ t) =
      (wideBesqMarkovSemigroup ν rate₂ hν h₀₂).kernel t x₂ (E₂ t) := by
    rw [show (fun w : RealPath × RealPath => w.2.val t) = (fun w : RealPath => w.val t) ∘ Prod.snd from rfl,
      preimage_comp, ← Measure.map_apply measurable_snd ((hEval t) (hMeas₂ t)),
      Measure.map_snd_prod, measure_univ, one_smul, ← Measure.map_apply (hEval t) (hMeas₂ t),
      hmap₂ t ht]
  have hs t : (A t)ᶜ ⊆ ((fun w : RealPath × RealPath => w.1.val t) ⁻¹' E₁ t) ∪
      ((fun w : RealPath × RealPath => w.2.val t) ⁻¹' E₂ t) := by
    intro w hw
    change ¬w.1.val t < w.2.val t at hw
    have hz : g t (w.1.val t) ≤ g t (w.2.val t) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (le_of_not_gt hw) (sq_nonneg _)))
    by_cases hm : g t (w.1.val t) ≤ (a₁ + a₂) / 2
    · left
      change ε ≤ |g t (w.1.val t) - a₁|
      exact le_trans (show ε ≤ -(g t (w.1.val t) - a₁) by dsimp only [ε]; linarith)
        (neg_le_abs _)
    · right
      change ε ≤ |g t (w.2.val t) - a₂|
      exact le_trans (show ε ≤ g t (w.2.val t) - a₂ by dsimp only [ε]; linarith)
        (le_abs_self _)
  have hl₁ := tendsto_wideBesqMarkovSemigroup_scaled_probe_deviation hν h₀ hx₁ hε
  have hl₂ := tendsto_wideBesqMarkovSemigroup_scaled_probe_deviation hν h₀₂ hx₂ hε
  have hsum : Tendsto (fun t => (wideBesqMarkovSemigroup ν rate₁ hν h₀).kernel t x₁ (E₁ t) +
      (wideBesqMarkovSemigroup ν rate₂ hν h₀₂).kernel t x₂ (E₂ t)) atTop (𝓝 0) := by
    simpa only [add_zero, E₁, E₂, g, a₁, a₂] using hl₁.add hl₂
  have hbad : Tendsto (fun t => (P.prod R) ((A t)ᶜ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Eventually.of_forall fun _ => bot_le
    · filter_upwards [eventually_gt_atTop (0 : Time)] with t ht
      exact ((measure_mono (hs t)).trans (measure_union_le _ _)).trans_eq
        (congrArg₂ (· + ·) (hb₁ t ht) (hb₂ t ht))
  have hgood t : (P.prod R) (A t) = 1 - (P.prod R) ((A t)ᶜ) := by
    simpa only [compl_compl] using prob_compl_eq_one_sub (μ := P.prod R) (hA t).compl
  change Tendsto (fun t => (P.prod R) (A t)) atTop (𝓝 1)
  simp_rw [hgood]
  simpa only [tsub_zero] using
    ENNReal.Tendsto.sub tendsto_const_nhds hbad (Or.inl ENNReal.one_ne_top)


/-- The asymptotic ordering input of Section 3 is determined by the literal
wide BESQ densities at the strictly positive starts required by that section. -/
theorem DiffusionFamily.IsAdmissible.asymptoticallyOrdered_of_besq
    {D : DiffusionFamily} (hD : D.IsAdmissible) {ν : ℝ} (hν : 0 ≤ ν)
    (hI : D.interval = Ioi 0) (hp : D.p = besqDensity ν)
    (hψ : D.eigenfunction = besselPhi ν) : D.AsymptoticallyOrdered := by
  intro r₁ r₂ h₁ hr x₁ hx₁ x₂ hx₂
  have h₂ := h₁.trans hr.le
  have hs₁ := (hD.2 r₁ h₁).2.2.2 x₁ hx₁
  have hs₂ := (hD.2 r₂ h₂).2.2.2 x₂ hx₂
  let _ := hs₁.2.1.1
  let _ := hs₂.2.1.1
  apply tendsto_ordered_pair_of_wideBesq_marginals hν h₁ hr
    (show 0 ≤ x₁ from (hI ▸ hx₁).le) (show 0 ≤ x₂ from (hI ▸ hx₂).le)
  · intro t ht
    rw [hs₁.2.1.map_eq_kernel (hs₁.1.mono fun _ hw => hw.1) t]
    exact (hD.2 r₁ h₁).kernel_eq_wideBesq hν h₁ hI hp hψ t hx₁
  · intro t ht
    rw [hs₂.2.1.map_eq_kernel (hs₂.1.mono fun _ hw => hw.1) t]
    exact (hD.2 r₂ h₂).kernel_eq_wideBesq hν h₂ hI hp hψ t hx₂

/-- The paper's general conditioned density agrees with its matrix-Brownian
density on strict rows, allowing a first rate equal to zero. -/
theorem generalConditionedDensity_besq_eq_driftSpectralDensity {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time)
    {x y : Row n} (hx : x ∈ positiveChamber n) (hy : y ∈ positiveChamber n) :
    generalConditionedDensity (besselPhi ν) (besqDensity ν)
      (fun i => μ.val i / 2) t x y = driftSpectralDensity ν μ.val t x y := by
  let rate : Row n := fun i => μ.val i / 2
  have hr : ∀ i, 0 ≤ rate i := fun i => div_nonneg (μ.property.1 i) (by norm_num)
  have hrm : StrictMono rate := hμ.div_const (by norm_num)
  have hdet := (det_besselPhi_pos_of_nonneg_rates hν rate x hrm hx.2 hr hx.1).ne'
  rw [generalConditionedDensity, determinantH, determinantH,
    driftSpectralDensity_of_strictMono _ _ hμ hx.2 hy.2 hdet]
  have hsum : ∑ i, μ.val i / 2 = (∑ i, μ.val i) / 2 := by simp only [Finset.sum_div]
  rw [hsum]
  congr 2
  ring_nf

/-- The exact BESQ conditioning conclusion specializes the general Section 3
theorem using asymptotic ordering and the literal BESQ density and eigenfunctions. -/
theorem besq_conditioning_of_admissible_closedParameters {n : ℕ} (D : DiffusionFamily)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (hI : D.interval = Ioi 0)
    (hp : D.p = besqDensity (δ / 2 - 1)) (hψ : D.eigenfunction = besselPhi (δ / 2 - 1))
    (hD : D.IsAdmissible) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x : Chamber n,
        let P := independentLaw (fun i => D.paths (μ.val i / 2)) x.val
        let A := noCollision (n := n) (Ioi 0)
        0 < P A ∧ HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ (x : Chamber n) (t : Time), 0 < t →
        HasDensityOn (Q.kernel t x.val) volume (positiveChamber n)
          (driftSpectralDensity (δ / 2 - 1) μ.val t x.val) := by
  have hν : 0 ≤ δ / 2 - 1 := by linarith
  let rate : Row n := fun i => μ.val i / 2
  have hr0 : ∀ i, 0 ≤ rate i := fun i => div_nonneg (μ.property.1 i) (by norm_num)
  have hr : StrictMono rate := hμ.div_const (by norm_num)
  have hAO := hD.asymptoticallyOrdered_of_besq hν hI hp hψ
  obtain ⟨Q, hQ, hDensity⟩ := section3 n D rate hD hAO hr hr0
  rw [hI] at hQ hDensity
  refine ⟨Q, ?_, ?_⟩
  · intro x
    obtain ⟨hH, hSurvival, hLaw⟩ := hQ x.val x.property
    refine ⟨?_, hLaw⟩
    rw [hSurvival]
    exact ENNReal.ofReal_pos.mpr (div_pos hH (Finset.prod_pos fun i _ =>
      (hD.2 _ (hr0 i)).2.2.1 _ (hI.ge (x.property.1 i))))
  · intro x t ht
    apply (hDensity x.val x.property t ht).congr_ae
    filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    rw [hp, hψ]
    exact generalConditionedDensity_besq_eq_driftSpectralDensity hν μ hμ t x.property hy

theorem besq_conditioning_of_admissible {n : ℕ} (D : DiffusionFamily)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : Chamber n) (hI : D.interval = Ioi 0)
    (hp : D.p = besqDensity (δ / 2 - 1)) (hψ : D.eigenfunction = besselPhi (δ / 2 - 1))
    (hD : D.IsAdmissible) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x : Chamber n,
        let P := independentLaw (fun i => D.paths (μ.val i / 2)) x.val
        let A := noCollision (n := n) (Ioi 0)
        0 < P A ∧ HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ (x : Chamber n) (t : Time), 0 < t →
        HasDensityOn (Q.kernel t x.val) volume (positiveChamber n)
          (driftSpectralDensity (δ / 2 - 1) μ.val t x.val) :=
  besq_conditioning_of_admissible_closedParameters D δ hδ
    ⟨μ.val, ⟨fun i => (μ.property.1 i).le, μ.property.2.monotone⟩⟩
    μ.property.2 hI hp hψ hD

end MatrixBMDrift
