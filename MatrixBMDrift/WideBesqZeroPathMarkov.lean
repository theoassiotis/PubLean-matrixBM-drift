module

public import MatrixBMDrift.WideBesqZeroPathTilt
public import MatrixBMDrift.DiffusionDoobTilt

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace MatrixBMDrift

/-- A full clamped-horizon law determines the likelihood of every event in
the full natural past, including uncountably many evaluation times. -/
theorem path_likelihood_event_of_clamp {P Q : Measure RealPath}
    (L : RealPath → ℝ≥0∞) (T : Time)
    (hLaw : Q.map (clampRealPath T) = (P.withDensity L).map (clampRealPath T))
    (A : Set RealPath)
    (hA : MeasurableSet[naturalPast (fun t (w : RealPath) => w.val t) T] A) :
    Q A = (P.withDensity L) A := by
  have hAm : MeasurableSet A := naturalPast_le _
    (fun t => (measurable_pi_apply t).comp measurable_subtype_coe) T A hA
  have heq : clampRealPath T ⁻¹' A = A := by
    rw [naturalPast_eq_comap_restriction] at hA
    obtain ⟨U,hU,rfl⟩ := hA
    ext w
    have hh : (fun u : Iic T => (clampRealPath T w).val u) =
        fun u : Iic T => w.val u := by
      funext u
      exact congrArg w.val (min_eq_left u.property)
    change ((fun u : Iic T => (clampRealPath T w).val u) ∈ U) ↔
      ((fun u : Iic T => w.val u) ∈ U)
    rw [hh]
  have hh := congrArg (fun ν : Measure RealPath => ν A) hLaw
  rw [Measure.map_apply (measurable_clampRealPath T) hAm,
    Measure.map_apply (measurable_clampRealPath T) hAm, heq] at hh
  exact hh

private theorem restrict_terminal_of_clamp {P Q : Measure RealPath}
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) (T : Time)
    (hLaw : Q.map (clampRealPath T) =
      (P.withDensity (fun w => h (w.val T))).map (clampRealPath T))
    {S : Time} (hST : S ≤ T) (A : Set RealPath)
    (hA : MeasurableSet[naturalPast (fun t (w : RealPath) => w.val t) S] A) :
    (Q.restrict A).map (fun w => w.val T) =
      ((P.restrict A).map (fun w => w.val T)).withDensity h := by
  have hEval (t : Time) : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hAm : MeasurableSet A := naturalPast_le _ hEval S A hA
  have hmono : naturalPast (fun t (w : RealPath) => w.val t) S ≤
      naturalPast (fun t (w : RealPath) => w.val t) T :=
    iSup_le fun r => le_iSup_of_le ⟨r.val,r.property.trans hST⟩ le_rfl
  have hAT : MeasurableSet[naturalPast (fun t (w : RealPath) => w.val t) T] A := hmono A hA
  rw [← map_withDensity_comp (P.restrict A) _ (hEval T) h hh,
    ← restrict_withDensity hAm]
  ext B hB
  rw [Measure.map_apply (hEval T) hB,Measure.map_apply (hEval T) hB,
    Measure.restrict_apply (hEval T hB),Measure.restrict_apply (hEval T hB)]
  exact path_likelihood_event_of_clamp _ T hLaw _
    ((measurable_naturalPast (fun t (w : RealPath) => w.val t) le_rfl hB).inter hAT)

/-- A local Doob row formula on the actual state support suffices to transfer
the full natural-filtration Markov law across finite-horizon likelihoods. -/
theorem hasMarkovLaw_of_clamp_doob {P Q : Measure RealPath}
    {K R : MarkovSemigroup ℝ}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) K)
    (hQ : IsProbabilityMeasure Q) (I : Set ℝ) (hIm : MeasurableSet I)
    (hI : ∀ᵐ w ∂P, ∀ t, w.val t ∈ I)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h)
    (hpos : ∀ x, 0 < h x ∧ h x < ∞)
    (c : Time → ℝ≥0∞) (hc : ∀ t, 0 < c t ∧ c t < ∞)
    (hcAdd : ∀ s t, c (s+t) = c t * c s) (a : ℝ≥0∞)
    (hR : ∀ t x, x ∈ I → letI := K.isMarkov t
      InterlacingDiffusions.hTransform (K.kernel t) (c t) h x = R.kernel t x)
    (hLaw : ∀ T, Q.map (clampRealPath T) =
      (P.withDensity (fun w => (a*(c T)⁻¹)*h (w.val T))).map (clampRealPath T)) :
    HasMarkovLaw Q (fun t (w : RealPath) => w.val t) R := by
  letI := hP.1
  letI := hQ
  let (t : Time) : IsMarkovKernel (K.kernel t) := K.isMarkov t
  have hEval (t : Time) : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  refine ⟨hQ,hEval,?_⟩
  intro s t A D hA hD
  have hprev := restrict_terminal_of_clamp (fun y => (a*(c s)⁻¹)*h y)
    (measurable_const.mul hh) s (hLaw s) le_rfl A hA
  have hnext := restrict_terminal_of_clamp (fun y => (a*(c (s+t))⁻¹)*h y)
    (measurable_const.mul hh) (s+t) (hLaw (s+t)) le_self_add A hA
  have hbind := hP.restrict_map_eq_bind (le_self_add : s ≤ s+t) A hA
  rw [add_tsub_cancel_left] at hbind
  have hdecay : a*(c (s+t))⁻¹ = (a*(c s)⁻¹)*(c t)⁻¹ := by
    rw [hcAdd, ENNReal.mul_inv (Or.inl (hc t).1.ne') (Or.inl (hc t).2.ne)]
    ac_rfl
  have hsupp : ∀ᵐ x ∂(P.restrict A).map (fun w => w.val s), x ∈ I := by
    exact (ae_map_iff (hEval s).aemeasurable hIm).mpr
      ((ae_restrict_of_ae hI).mono fun w hw => hw s)
  have hprop : (Q.restrict A).map (fun w => w.val (s+t)) =
      ((Q.restrict A).map (fun w => w.val s)).bind (R.kernel t) := by
    rw [hnext,hprev,hdecay,hbind]
    rw [InterlacingDiffusions.withDensity_bind_eq_bind_hTransform_of_positive _ _ hh hpos]
    apply Measure.bind_congr_right
    filter_upwards [hsupp.filter_mono (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))] with x hx
    exact hR t x hx
  have hm := congrArg (fun μ : Measure ℝ => μ D) hprop
  rw [Measure.map_apply (hEval (s+t)) hD,Measure.restrict_apply (hEval (s+t) hD),
    Measure.bind_apply hD (Kernel.aemeasurable _),
    lintegral_map ((R.kernel t).measurable_coe hD) (hEval s)] at hm
  simpa only [inter_comm] using hm

theorem measurable_wideBesqZeroPathH {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) :
    Measurable (wideBesqWeight ν rate) :=
  Measurable.ite measurableSet_Ici
    (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal measurable_const

theorem wideBesqZeroPathH_posfin {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (x : ℝ) :
    0 < wideBesqWeight ν rate x ∧ wideBesqWeight ν rate x < ∞ := by
  unfold wideBesqWeight
  split_ifs with hx
  · exact ⟨ENNReal.ofReal_pos.mpr (besselPhi_pos hν hrate hx), ENNReal.ofReal_lt_top⟩
  · norm_num

/-- The exact existing wide BESQ row is the endpoint eigenfunction transform
of the ordinary BESQ row on the closed nonnegative state space. -/
theorem wideBesqZeroPath_doob_row {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (t : Time) {x : ℝ} (hx : 0 ≤ x) :
    letI := (besqMarkovSemigroup ν hν).isMarkov t
    InterlacingDiffusions.hTransform ((besqMarkovSemigroup ν hν).kernel t)
      (besqGrowth rate t) (wideBesqWeight ν rate) x = wideBesqTransition ν rate hν t x := by
  letI := growthBesqKernel_finite hν rate t
  letI := isMarkovKernel_besqTransition hν t
  letI := (besqMarkovSemigroup ν hν).isMarkov t
  change InterlacingDiffusions.hTransform (besqTransition ν t) _ _ x =
    InterlacingDiffusions.hTransform (growthBesqKernel ν rate t) _ _ x
  unfold InterlacingDiffusions.hTransform InterlacingDiffusions.weightedKernel
  rw [Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight
      (measurable_wideBesqZeroPathH hν rate) (measurable_wideBesqZeroPathH hν rate) _),
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight
      (measurable_wideBesqZeroPathH hν rate) (measurable_wideBesqZeroPathH hν rate) _),
    growthBesqKernel_nonneg ν rate t hx]

/-- The constructed global law has the exact wide BESQ semigroup in its
full natural filtration, together with every finite-horizon likelihood. -/
theorem exists_wideBesq_zero_markov_pathLaw {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    {P : Measure RealPath}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hinit : ∀ᵐ w ∂P, w.val 0 = 0)
    (hNonneg : ∀ᵐ w ∂P, ∀ t, 0 ≤ w.val t) :
    ∃ Q : Measure RealPath,
      HasMarkovLaw Q (fun t (w : RealPath) => w.val t)
        (wideBesqMarkovSemigroup ν rate hν hrate) ∧
      ∀ T, Q.map (clampRealPath T) =
        (P.withDensity (wideBesqZeroPathLikelihood ν rate T)).map (clampRealPath T) := by
  obtain ⟨Q,hQ,hQT⟩ := exists_wideBesq_zero_pathLaw hν hrate hP hinit hNonneg
  refine ⟨Q,?_,hQT⟩
  refine hasMarkovLaw_of_clamp_doob hP hQ (Ici 0) measurableSet_Ici hNonneg
    (wideBesqWeight ν rate) (measurable_wideBesqZeroPathH hν rate)
    (wideBesqZeroPathH_posfin hν hrate) (besqGrowth rate) ?_ ?_
    ((wideBesqWeight ν rate 0)⁻¹) ?_ ?_
  · intro t
    exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _),ENNReal.ofReal_lt_top⟩
  · intro s t
    simp only [besqGrowth,NNReal.coe_add,mul_add,Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_comm _ _
  · intro t x hx
    exact wideBesqZeroPath_doob_row hν hrate t hx
  · intro T
    rw [hQT T]
    congr 1
    apply withDensity_congr_ae
    filter_upwards [hNonneg] with w hw
    unfold wideBesqZeroPathLikelihood
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_div_of_pos (besselPhi_pos hν hrate (le_refl 0))]
    simp only [wideBesqWeight,ite_eq_left (hw T),ite_eq_left (le_refl (0 : ℝ)),besqGrowth]
    rw [neg_mul, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    simp only [div_eq_mul_inv]
    ac_rfl

/-- Any null event observable on a finite horizon remains null under the
locally absolutely continuous global law. -/
theorem ae_of_clamp_likelihood {P Q : Measure RealPath} (L : Time → RealPath → ℝ≥0∞)
    (hLaw : ∀ T, Q.map (clampRealPath T) = (P.withDensity (L T)).map (clampRealPath T))
    (T : Time) (A : Set RealPath)
    (hA : MeasurableSet[naturalPast (fun t (w : RealPath) => w.val t) T] A)
    (hPA : ∀ᵐ w ∂P, w ∈ A) : ∀ᵐ w ∂Q, w ∈ A := by
  rw [ae_iff] at hPA ⊢
  change Q Aᶜ = 0
  rw [path_likelihood_event_of_clamp (L T) T (hLaw T) Aᶜ hA.compl]
  exact withDensity_absolutelyContinuous P (L T) hPA

private theorem measurableSet_realPath_positive_interval (ε T : Time) :
    MeasurableSet[naturalPast (fun t (w : RealPath) => w.val t) T]
      {w | ∀ t : Icc ε T, 0 < w.val t} := by
  letI : MeasurableSpace RealPath := naturalPast (fun t (w : RealPath) => w.val t) T
  by_cases hh : ε ≤ T
  · letI : CompactSpace (Icc ε T) := isCompact_iff_compactSpace.mp isCompact_Icc
    letI : Nonempty (Icc ε T) := ⟨⟨ε,le_refl ε,hh⟩⟩
    exact InterlacingDiffusions.Stochastic.measurableSet_forall_mem_open_of_continuous_paths
      (fun (t : Icc ε T) (w : RealPath) => w.val t)
      (fun t => measurable_naturalPast (fun t (w : RealPath) => w.val t) t.property.2)
      (fun w => w.property.comp continuous_subtype_val) isOpen_Ioi
  · have he : IsEmpty (Icc ε T) := ⟨fun t => hh (t.property.1.trans t.property.2)⟩
    have heq : {w : RealPath | ∀ t : Icc ε T, 0 < w.val t} = univ := by
      ext w
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      intro t
      exact isEmptyElim t
    rw [heq]
    exact MeasurableSet.univ

/-- Local absolute continuity transfers simultaneous strict positivity at
all positive times, including arbitrarily close to the entrance time. -/
theorem ae_positive_time_of_clamp_likelihood {P Q : Measure RealPath}
    (L : Time → RealPath → ℝ≥0∞)
    (hLaw : ∀ T, Q.map (clampRealPath T) = (P.withDensity (L T)).map (clampRealPath T))
    (hP : ∀ᵐ w ∂P, ∀ t : Time, 0 < t → 0 < w.val t) :
    ∀ᵐ w ∂Q, ∀ t : Time, 0 < t → 0 < w.val t := by
  have hlocal (m n : ℕ) : ∀ᵐ w ∂Q,
      ∀ t : Icc (1/(m+1 : Time)) (n : Time), 0 < w.val t := by
    apply ae_of_clamp_likelihood L hLaw n _ (measurableSet_realPath_positive_interval _ _)
    filter_upwards [hP] with w hw t
    apply hw t
    exact lt_of_lt_of_le (by positivity) t.property.1
  have hall : ∀ᵐ w ∂Q, ∀ m n : ℕ,
      ∀ t : Icc (1/(m+1 : Time)) (n : Time), 0 < w.val t := by
    simp only [ae_all_iff]
    exact hlocal
  filter_upwards [hall] with w hw t ht
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact hw m n ⟨t,hm.le,hn.le⟩

/-- The global wide law retains its zero start and the ordinary law's
simultaneous strict positivity at every positive time. -/
theorem wideBesq_zero_path_support {ν rate : ℝ} {P Q : Measure RealPath}
    (hLaw : ∀ T, Q.map (clampRealPath T) =
      (P.withDensity (wideBesqZeroPathLikelihood ν rate T)).map (clampRealPath T))
    (hinit : ∀ᵐ w ∂P, w.val 0 = 0)
    (hpos : ∀ᵐ w ∂P, ∀ t : Time, 0 < t → 0 < w.val t) :
    ∀ᵐ w ∂Q, w.val 0 = 0 ∧ ∀ t : Time, 0 < t → 0 < w.val t := by
  have hi : ∀ᵐ w ∂Q, w.val 0 = 0 :=
    ae_of_clamp_likelihood _ hLaw 0 _
      (measurableSet_eq_fun (measurable_naturalPast
        (fun t (w : RealPath) => w.val t) le_rfl) measurable_const) hinit
  exact hi.and (ae_positive_time_of_clamp_likelihood _ hLaw hpos)

end MatrixBMDrift
