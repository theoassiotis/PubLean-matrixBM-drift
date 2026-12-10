module

public import MatrixBMDrift.GibbsReferenceDisintegration

/-!
# Normalization of the deterministic Gibbs law

This proves the mass and deterministic upper marginal in Proposition 4.16
(arXiv:2107.05028v2), by induction using the two normalized links of
Proposition 4.8. No dynamical statement is asserted here.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace MatrixBMDrift
noncomputable section

private theorem densityOn_univ_eq_lintegral_indicator {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (S : Set A) (hS : MeasurableSet S) (w : A → ℝ) :
    densityOn μ S w univ = ∫⁻ x, S.indicator (fun x => ENNReal.ofReal (w x)) x ∂μ := by
  rw [densityOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator hS]

/-- The equal-link density extended by zero outside its interlacing fibre. -/
def equalLinkCarrierDensity {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ)
    (y : Row n) : Row n → ℝ≥0∞ :=
  {x | x ∈ positiveChamber n ∧ equalInterlaces x y}.indicator
    (fun x => ENNReal.ofReal (equalLinkWeight D rate θ x / equalLinkNormalizer D rate θ y))

/-- The unequal-link density extended by zero outside its interlacing fibre. -/
def unequalLinkCarrierDensity {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ)
    (z : Row (n + 1)) : Row n → ℝ≥0∞ :=
  {y | y ∈ positiveChamber n ∧ unequalInterlaces y z}.indicator
    (fun y => ENNReal.ofReal (unequalLinkWeight D rate θ y / unequalLinkNormalizer D rate θ z))

/-- Interior regularity makes each fixed-upper equal-link carrier density Borel. -/
theorem measurable_equalLinkCarrierDensity {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (rate : Row n) (θ : ℝ) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθ : 0 ≤ θ) (hθD : D.IsAdmissibleAt θ)
    (y : Row n) : Measurable (equalLinkCarrierDensity D rate θ y) := by
  classical
  let S := {x : Row n | x ∈ positiveChamber n ∧ equalInterlaces x y}
  let C := {x : Row n // x ∈ S}
  have hψ (r : Fin n) : ContinuousOn (D.eigenfunction (rate r)) (Ioi 0) :=
    hI ▸ ((hrD r).eigenfunction_smooth_generator_on (hr0 r) isOpen_Ioi
      (hI ▸ subset_rfl)).1.continuousOn
  have hv' : ContDiffOn ℝ 2 (D.eigenfunction θ) (Ioi 0) :=
    (hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi (hI ▸ subset_rfl)).1
  have hvpos : ∀ u ∈ Ioi (0 : ℝ), 0 < D.eigenfunction θ u :=
    fun u hu => hθD.2.2.1 u (hI ▸ hu)
  have ha : ContinuousOn D.a (Ioi 0) := hI ▸ hcoef.2.1.continuousOn
  have hb : ContinuousOn D.b (Ioi 0) := hI ▸ hcoef.2.2.1.continuousOn
  have ha0 : ∀ u ∈ Ioi (0 : ℝ), D.a u ≠ 0 :=
    fun u hu => (hcoef.2.2.2 u (hI ▸ hu)).ne'
  have hm := speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb ha0
  have hcoord (i : Fin n) : Continuous (fun x : C => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hpos (i : Fin n) (x : C) : x.val i ∈ Ioi (0 : ℝ) := x.property.1.1 i
  have hψc (r i : Fin n) : Continuous (fun x : C => D.eigenfunction (rate r) (x.val i)) :=
    (hψ r).comp_continuous (hcoord i) (hpos i)
  have hvc (i : Fin n) : Continuous (fun x : C => D.eigenfunction θ (x.val i)) :=
    hv'.continuousOn.comp_continuous (hcoord i) (hpos i)
  have hd : Continuous (fun x : C => determinantH D.eigenfunction rate x.val) := by
    apply continuous_id.matrix_det.comp
    exact continuous_pi fun i => continuous_pi fun j => hψc i j
  have heq (x : C) (i : Fin n) :
      speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) (x.val i) =
        (D.eigenfunction θ (x.val i) / D.eigenfunction θ 1) ^ 2 *
          speedDensity D.a D.b (x.val i) :=
    speedDensity_wideDrift isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb ha0 hv' hvpos (hpos i x)
  have hw : Continuous (fun x : C => equalLinkWeight D rate θ x.val / equalLinkNormalizer D rate θ y) := by
    simp_rw [equalLinkWeight, relativeDeterminantH, heq]
    apply Continuous.div_const
    apply Continuous.mul
    · exact hd.div (continuous_finsetProd _ (fun i _ => hvc i))
        (fun x => Finset.prod_ne_zero_iff.mpr fun i _ => (hvpos _ (hpos i x)).ne')
    · exact continuous_finsetProd _ (fun i _ =>
        (((hvc i).div_const _).pow 2).mul (hm.comp_continuous (hcoord i) (hpos i)))
  have hh := hw.measurable.ennreal_ofReal.dite (g := fun _ => (0 : ℝ≥0∞))
    measurable_const (measurableSet_equalFibre y)
  convert hh using 1
  funext x
  by_cases hx : x ∈ S <;> simp [equalLinkCarrierDensity, Set.indicator, S] at hx ⊢


/-- Exact factorization of the nonnegative carrier density, including all
zero extensions, in the reference-disintegration coordinates. -/
theorem gibbsCarrierDensity_append {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (x : HalfArray n) (y : Row n) (z : Row (n + 1))
    (hz : z ∈ positiveChamber (n + 1)) :
    {a : HalfArray (n + 1) | InHalfArray a}.indicator
      (fun a => ENNReal.ofReal (gibbsDensity (by omega) D.a D.b D.eigenfunction
        (appendParameter rate θ) a)) (appendHalfArray hn x y z) =
      ({a : HalfArray n | InHalfArray a}.indicator
        (fun a => ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate a)) x *
        equalLinkCarrierDensity D rate θ y (topRow hn x)) *
        unequalLinkCarrierDensity D rate θ z y := by
  classical
  by_cases hx : InHalfArray x
  · by_cases hy : y ∈ positiveChamber n ∧ unequalInterlaces y z
    · by_cases he : topRow hn x ∈ positiveChamber n ∧ equalInterlaces (topRow hn x) y
      · have ha : InHalfArray (appendHalfArray hn x y z) :=
          (inHalfArray_append_iff hn x y z).2 ⟨hx, hy.1, hz, he.2, hy.2⟩
        simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left ha, ite_eq_left hx]
        simp only [equalLinkCarrierDensity, unequalLinkCarrierDensity,
          Set.indicator, Set.mem_ofPred_eq, ite_eq_left he, ite_eq_left hy]
        rw [gibbsDensity_append_of_halfArray hn D hI hcoef hzero hentrance rate θ hrate hrD hθD x y z ha,
          ENNReal.ofReal_mul (gibbsDensity_pos hn D hI hcoef hzero hentrance rate hrate.2.1
            (fun i => (hrate.2.2 i).1) hrD hx).le,
          ENNReal.ofReal_mul (div_nonneg
            (equalLinkWeight_pos hI hcoef hθD he.1
              (determinantH_pos hI hcoef hzero hentrance hrate.2.1
                (fun i => (hrate.2.2 i).1) hrD he.1)).le
            (equalLinkNormalizer_pos hI hcoef hzero hentrance hrate hrD hθD hy.1).le)]
        exact mul_assoc _ _ _ |>.symm
      · have ha : ¬InHalfArray (appendHalfArray hn x y z) := by
          intro ha
          have hh := (inHalfArray_append_iff hn x y z).1 ha
          exact he ⟨topRow_mem_positiveChamber hn hx.1, hh.2.2.2.1⟩
        simp only [equalLinkCarrierDensity, Set.indicator, Set.mem_ofPred_eq, ite_eq_right ha,
          ite_eq_right he, mul_zero, zero_mul]
    · have ha : ¬InHalfArray (appendHalfArray hn x y z) := by
        intro ha
        have hh := (inHalfArray_append_iff hn x y z).1 ha
        exact hy ⟨hh.2.1, hh.2.2.2.2⟩
      simp only [unequalLinkCarrierDensity, Set.indicator, Set.mem_ofPred_eq, ite_eq_right ha,
        ite_eq_right hy, mul_zero]
  · have ha : ¬InHalfArray (appendHalfArray hn x y z) := by
      intro ha
      exact hx ((inHalfArray_append_iff hn x y z).1 ha).1
    simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right ha, ite_eq_right hx, zero_mul]


/-- Appending a parameter above all existing rates preserves strict order. -/
theorem strictMono_appendParameter {n : ℕ} (rate : Row n) (θ : ℝ)
    (hr : StrictMono rate) (hbelow : ∀ i, rate i < θ) :
    StrictMono (appendParameter rate θ) := by
  intro i j hij
  by_cases hj : j.val < n
  · have hi : i.val < n := lt_trans hij hj
    simp only [appendParameter, hi, hj, dite_true]
    exact hr hij
  · have hi : i.val < n := by have := j.isLt; change i.val < j.val at hij; omega
    simp only [appendParameter, hi, hj, dite_true, dite_false]
    exact hbelow _

private theorem equalLinkCarrierDensity_mass {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (y : Row n) (hy : y ∈ positiveChamber n) :
    (∫⁻ u in positiveChamber n, equalLinkCarrierDensity D rate θ y u) = 1 := by
  rw [setLIntegral_eq_of_support_subset (by
    intro u hu
    by_contra h
    have hz : equalLinkCarrierDensity D rate θ y u = 0 := by
      simp [equalLinkCarrierDensity, Set.indicator, h]
    exact hu hz)]
  let hp := equalLevelLink_isProbabilityMeasure hI hcoef hzero hentrance hrate hrD hθD hy
  change (∫⁻ u, {x | x ∈ positiveChamber n ∧ equalInterlaces x y}.indicator
    (fun x => ENNReal.ofReal (equalLinkWeight D rate θ x / equalLinkNormalizer D rate θ y)) u) = 1
  rw [← densityOn_univ_eq_lintegral_indicator _ _ (measurableSet_equalFibre y)]
  exact hp.measure_univ

/-- One induction step for the exact deterministic-top Gibbs normalization. -/
theorem deterministicGibbs_step_isProbabilityMeasure {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (hnorm : ∀ u ∈ positiveChamber n,
      IsProbabilityMeasure (densityOn (gibbsReference hn u) {x | InHalfArray x}
        (gibbsDensity hn D.a D.b D.eigenfunction rate)))
    (z : Row (n + 1)) (hz : z ∈ positiveChamber (n + 1)) :
    IsProbabilityMeasure (densityOn (gibbsReference (by omega : 0 < n + 1) z)
      {x | InHalfArray x} (gibbsDensity (by omega) D.a D.b D.eigenfunction (appendParameter rate θ))) := by
  classical
  let w := gibbsDensity hn D.a D.b D.eigenfunction rate
  let F := {x : HalfArray n | InHalfArray x}.indicator (fun x => ENNReal.ofReal (w x))
  let H := {x : HalfArray (n + 1) | InHalfArray x}.indicator
    (fun x => ENNReal.ofReal (gibbsDensity (by omega) D.a D.b D.eigenfunction (appendParameter rate θ) x))
  have hF : Measurable F := measurable_gibbsDensity_indicator hn D hI hcoef hzero hentrance rate
    hrate.2.1 (fun i => (hrate.2.2 i).1) hrD
  have hH : Measurable H := by
    apply measurable_gibbsDensity_indicator (by omega) D hI hcoef hzero hentrance
      (appendParameter rate θ) (strictMono_appendParameter rate θ hrate.2.1 (fun i => (hrate.2.2 i).2))
    · intro i
      unfold appendParameter
      split_ifs
      · exact (hrate.2.2 _).1
      · exact hrate.1
    · intro i
      unfold appendParameter
      split_ifs
      · exact hrD _
      · exact hθD
  have hE (y : Row n) : Measurable (equalLinkCarrierDensity D rate θ y) :=
    measurable_equalLinkCarrierDensity D hI hcoef rate θ (fun i => (hrate.2.2 i).1) hrD hrate.1 hθD y
  have hinner (y : Row n) :
      (∫⁻ x : HalfArray n, H (appendHalfArray hn x y z)) = unequalLinkCarrierDensity D rate θ z y := by
    simp_rw [show ∀ x, H (appendHalfArray hn x y z) =
      (F x * equalLinkCarrierDensity D rate θ y (topRow hn x)) * unequalLinkCarrierDensity D rate θ z y from
        fun x => gibbsCarrierDensity_append hn D hI hcoef hzero hentrance rate θ hrate hrD hθD x y z hz]
    rw [lintegral_mul_const (f := fun x => F x * equalLinkCarrierDensity D rate θ y (topRow hn x))
      _ (hF.mul ((hE y).comp (measurable_topRow hn))),
      lintegral_volume_densityOn_topRow_of_normalized hn w hF hnorm _ (hE y)]
    by_cases hy : y ∈ positiveChamber n
    · rw [equalLinkCarrierDensity_mass D hI hcoef hzero hentrance rate θ hrate hrD hθD y hy, one_mul]
    · have hzero : unequalLinkCarrierDensity D rate θ z y = 0 := by
        simp [unequalLinkCarrierDensity, Set.indicator, hy]
      rw [hzero, mul_zero]
  constructor
  rw [densityOn_univ_eq_lintegral_indicator _ _ (measurableSet_InHalfArray _)]
  change (∫⁻ a, H a ∂gibbsReference (by omega) z) = 1
  rw [lintegral_gibbsReference_append hn z H hH]
  have hcomp : Measurable (fun p : HalfArray n × Row n => H (appendHalfArray hn p.1 p.2 z)) :=
    hH.comp ((gibbsArrayEquiv hn).symm.measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  rw [lintegral_lintegral_swap hcomp.aemeasurable]
  simp_rw [hinner]
  change (∫⁻ y, {x | x ∈ positiveChamber n ∧ unequalInterlaces x z}.indicator
    (fun x => ENNReal.ofReal (unequalLinkWeight D rate θ x / unequalLinkNormalizer D rate θ z)) y) = 1
  rw [← densityOn_univ_eq_lintegral_indicator _ _ (measurableSet_unequalFibre z)]
  exact (unequalLevelLink_isProbabilityMeasure hI hcoef hzero hentrance hrate hrD hθD hz).measure_univ


/-- The exact Gibbs density of Proposition 4.16 has unit mass at every
strict positive deterministic top row and every width, for fixed strictly
ordered nonnegative admissible rates. -/
theorem deterministicGibbs_isProbabilityMeasure {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (z : Row n) (hz : z ∈ positiveChamber n) :
    IsProbabilityMeasure (densityOn (gibbsReference hn z) {x | InHalfArray x}
      (gibbsDensity hn D.a D.b D.eigenfunction rate)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 0 < n
    · let r : Row n := fun i => rate i.castSucc
      let θ := rate (Fin.last n)
      have hr : StrictMono r := hrate.comp Fin.strictMono_castSucc
      have hbelow : ∀ i, r i < θ := fun i => hrate (Fin.castSucc_lt_last i)
      have hordered : orderedParametersBelow r θ :=
        ⟨hr0 _, hr, fun i => ⟨hr0 _, hbelow i⟩⟩
      have happ : appendParameter r θ = rate := by
        funext i
        unfold appendParameter
        split_ifs with hi
        · exact congrArg rate (Fin.ext rfl)
        · apply congrArg rate
          apply Fin.ext
          have := i.isLt
          dsimp [θ]
          omega
      rw [← happ]
      apply deterministicGibbs_step_isProbabilityMeasure hn' D hI hcoef hzero hentrance r θ
        hordered (fun i => hrD _) (hrD _)
      · intro u hu
        exact ih hn' r hr (fun i => hr0 _) (fun i => hrD _) u hu
      · exact hz
    · have hn0 : n = 0 := by omega
      subst n
      rw [deterministicGibbs_one D.a D.b D.eigenfunction rate hz
        ((hrD 0).2.2.1 _ (hI ▸ hz.1 0)).ne']
      infer_instance

/-- The deterministic upper marginal in Proposition 4.16. -/
theorem deterministicGibbs_top_marginal {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (z : Row n) (hz : z ∈ positiveChamber n) :
    (densityOn (gibbsReference hn z) {x | InHalfArray x}
      (gibbsDensity hn D.a D.b D.eigenfunction rate)).map (topRow hn) = Measure.dirac z := by
  let := deterministicGibbs_isProbabilityMeasure hn D hI hcoef hzero hentrance rate hrate hr0 hrD z hz
  exact densityOn_gibbsReference_map_topRow_of_probability hn z _ _


/-- The stipulated-top product reference depends measurably on its top row,
as witnessed by integration of every nonnegative Borel function. -/
theorem measurable_lintegral_gibbsReference {n : ℕ} (hn : 0 < n)
    (f : HalfArray n → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : Row n => ∫⁻ a, f a ∂gibbsReference hn z) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      simp_rw [gibbsReference_one, lintegral_dirac' _ hf]
      exact hf.comp measurable_singletonHalfArray
    | succ m =>
      simp_rw [lintegral_gibbsReference_append (by omega : 0 < m + 1) _ f hf]
      apply Measurable.lintegral_prod_right
      apply Measurable.lintegral_prod_right
      unfold Function.uncurry appendHalfArray
      fun_prop

/-- The exact deterministic Gibbs measures form a measurable kernel in the
prescribed upper row. This also handles rows outside the strict chamber. -/
theorem measurable_deterministicGibbs {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) :
    Measurable (fun z : Row n => densityOn (gibbsReference hn z) {x | InHalfArray x}
      (gibbsDensity hn D.a D.b D.eigenfunction rate)) := by
  rw [Measure.measurable_measure]
  intro S hS
  let F := {x : HalfArray n | InHalfArray x}.indicator
    (fun x => ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate x))
  have hF : Measurable F := measurable_gibbsDensity_indicator hn D hI hcoef hzero hentrance rate hrate hr0 hrD
  have heq (z : Row n) : densityOn (gibbsReference hn z) {x | InHalfArray x}
      (gibbsDensity hn D.a D.b D.eigenfunction rate) S =
        ∫⁻ a, S.indicator F a ∂gibbsReference hn z := by
    rw [densityOn, ← withDensity_indicator (measurableSet_InHalfArray n),
      withDensity_apply _ hS, lintegral_indicator hS]
  simp_rw [heq]
  exact measurable_lintegral_gibbsReference hn _ (hF.indicator hS)

/-- The probability assertion in Proposition 4.16 for every probability
mixture of strict positive upper rows. -/
theorem gibbsLaw_isProbabilityMeasure {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0) :
    IsProbabilityMeasure (gibbsLaw hn D.a D.b D.eigenfunction rate M) := by
  constructor
  unfold gibbsLaw
  rw [Measure.bind_apply MeasurableSet.univ
    (measurable_deterministicGibbs hn D hI hcoef hzero hentrance rate hrate hr0 hrD).aemeasurable]
  have hpos : ∀ᵐ z ∂M, z ∈ positiveChamber n := by
    rw [ae_iff]
    exact hM
  calc
    _ = ∫⁻ z : Row n, (1 : ℝ≥0∞) ∂M := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with z hz
      exact (deterministicGibbs_isProbabilityMeasure hn D hI hcoef hzero hentrance
        rate hrate hr0 hrD z hz).measure_univ
    _ = 1 := by simp

/-- The upper marginal assertion in Proposition 4.16, for arbitrary (even
nonfinite) measurable mixtures supported on the strict positive chamber. -/
theorem gibbsLaw_top_marginal {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (M : Measure (Row n)) (hM : M (positiveChamber n)ᶜ = 0) :
    (gibbsLaw hn D.a D.b D.eigenfunction rate M).map (topRow hn) = M := by
  unfold gibbsLaw
  rw [Measure.map_bind
    (measurable_deterministicGibbs hn D hI hcoef hzero hentrance rate hrate hr0 hrD).aemeasurable
    (measurable_topRow hn).aemeasurable]
  have hpos : ∀ᵐ z ∂M, z ∈ positiveChamber n := by
    rw [ae_iff]
    exact hM
  calc
    _ = M.bind Measure.dirac := by
      apply Measure.bind_congr_right
      exact hpos.mono fun z hz => deterministicGibbs_top_marginal hn D hI hcoef hzero hentrance
        rate hrate hr0 hrD z hz
    _ = M := Measure.bind_dirac


private theorem lintegral_densityOn_eq_indicator_mul {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (S : Set A) (hS : MeasurableSet S) (w : A → ℝ)
    (hw : AEMeasurable (S.indicator (fun x => ENNReal.ofReal (w x))) μ)
    (f : A → ℝ≥0∞) :
    (∫⁻ x, f x ∂densityOn μ S w) =
      ∫⁻ x, S.indicator (fun x => ENNReal.ofReal (w x)) x * f x ∂μ := by
  rw [densityOn, ← withDensity_indicator hS]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw
    (Filter.Eventually.of_forall (fun x => by
      by_cases hx : x ∈ S <;> simp [Set.indicator, hx])) f

private theorem aemeasurable_unequalLinkCarrierDensity {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (z : Row (n + 1)) (hz : z ∈ positiveChamber (n + 1)) :
    AEMeasurable (unequalLinkCarrierDensity D rate θ z) volume := by
  obtain ⟨hi, _⟩ := ((proposition48 n) D rate θ hI hcoef hzero hentrance
    hrate hrD hθD).2 z ⟨hz.1, hz.2.monotone⟩
  exact (aemeasurable_indicator_iff (measurableSet_unequalFibre z)).2
    ((hi.div_const _).aemeasurable.ennreal_ofReal)

/-- The lower-block sampling identity: given the middle row, first sample
its normalized equal link, then the exact deterministic Gibbs law below it. -/
theorem lintegral_lowerGibbs_equalLink {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (y : Row n)
    (f : HalfArray n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a : HalfArray n,
      {x | InHalfArray x}.indicator
        (fun x => ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate x)) a *
        equalLinkCarrierDensity D rate θ y (topRow hn a) * f a) =
      ∫⁻ u, ∫⁻ a, f a ∂densityOn (gibbsReference hn u) {x | InHalfArray x}
        (gibbsDensity hn D.a D.b D.eigenfunction rate) ∂equalLevelLink D rate θ y := by
  let F := {x : HalfArray n | InHalfArray x}.indicator
    (fun x => ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate x))
  have hF : Measurable F := measurable_gibbsDensity_indicator hn D hI hcoef hzero hentrance
    rate hrate.2.1 (fun i => (hrate.2.2 i).1) hrD
  have hE : Measurable (equalLinkCarrierDensity D rate θ y) :=
    measurable_equalLinkCarrierDensity D hI hcoef rate θ (fun i => (hrate.2.2 i).1) hrD hrate.1 hθD y
  have hprod : Measurable (fun a => F a * equalLinkCarrierDensity D rate θ y (topRow hn a) * f a) :=
    (hF.mul (hE.comp (measurable_topRow hn))).mul hf
  change (∫⁻ a, F a * equalLinkCarrierDensity D rate θ y (topRow hn a) * f a) = _
  rw [lintegral_volume_gibbsReference_all hn _ hprod]
  have hinner (u : Row n) :
      (∫⁻ a, F a * equalLinkCarrierDensity D rate θ y (topRow hn a) * f a ∂gibbsReference hn u) =
      equalLinkCarrierDensity D rate θ y u *
        ∫⁻ a, f a ∂densityOn (gibbsReference hn u) {x | InHalfArray x}
          (gibbsDensity hn D.a D.b D.eigenfunction rate) := by
    rw [lintegral_densityOn_eq_indicator_mul _ _ (measurableSet_InHalfArray n) _ hF.aemeasurable]
    calc
      _ = ∫⁻ a, equalLinkCarrierDensity D rate θ y u * (F a * f a) ∂gibbsReference hn u := by
        apply lintegral_congr_ae
        filter_upwards [ae_topRow_gibbsReference hn u] with a ha
        rw [ha]
        ac_rfl
      _ = _ := lintegral_const_mul _ (hF.mul hf)
  simp_rw [hinner]
  exact (lintegral_densityOn_eq_indicator_mul volume _ (measurableSet_equalFibre y) _
    hE.aemeasurable _).symm


/-- Exact deterministic-top sampling of Proposition 4.16: sample the middle
row by the unequal link, the next odd row by the equal link, and the lower
array by its deterministic Gibbs law. The identity holds for every
nonnegative Borel test function on the actual dependent half-array. -/
theorem lintegral_deterministicGibbs_step {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (z : Row (n + 1)) (hz : z ∈ positiveChamber (n + 1))
    (f : HalfArray (n + 1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂densityOn (gibbsReference (by omega : 0 < n + 1) z) {x | InHalfArray x}
      (gibbsDensity (by omega) D.a D.b D.eigenfunction (appendParameter rate θ))) =
      ∫⁻ y, ∫⁻ u, ∫⁻ a, f (appendHalfArray hn a y z)
        ∂densityOn (gibbsReference hn u) {x | InHalfArray x}
          (gibbsDensity hn D.a D.b D.eigenfunction rate)
        ∂equalLevelLink D rate θ y ∂unequalLevelLink D rate θ z := by
  classical
  let F := {x : HalfArray n | InHalfArray x}.indicator
    (fun x => ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate x))
  let H := {x : HalfArray (n + 1) | InHalfArray x}.indicator
    (fun x => ENNReal.ofReal (gibbsDensity (by omega) D.a D.b D.eigenfunction (appendParameter rate θ) x))
  have hF : Measurable F := measurable_gibbsDensity_indicator hn D hI hcoef hzero hentrance rate
    hrate.2.1 (fun i => (hrate.2.2 i).1) hrD
  have hH : Measurable H := by
    apply measurable_gibbsDensity_indicator (by omega) D hI hcoef hzero hentrance
      (appendParameter rate θ) (strictMono_appendParameter rate θ hrate.2.1 (fun i => (hrate.2.2 i).2))
    · intro i
      unfold appendParameter
      split_ifs
      · exact (hrate.2.2 _).1
      · exact hrate.1
    · intro i
      unfold appendParameter
      split_ifs
      · exact hrD _
      · exact hθD
  have hfa (y : Row n) : Measurable (fun a : HalfArray n => f (appendHalfArray hn a y z)) := by
    unfold appendHalfArray
    fun_prop
  have hinner (y : Row n) :
      (∫⁻ a : HalfArray n, H (appendHalfArray hn a y z) * f (appendHalfArray hn a y z)) =
      unequalLinkCarrierDensity D rate θ z y *
        ∫⁻ u, ∫⁻ a, f (appendHalfArray hn a y z)
          ∂densityOn (gibbsReference hn u) {x | InHalfArray x}
            (gibbsDensity hn D.a D.b D.eigenfunction rate) ∂equalLevelLink D rate θ y := by
    have hE : Measurable (equalLinkCarrierDensity D rate θ y) :=
      measurable_equalLinkCarrierDensity D hI hcoef rate θ (fun i => (hrate.2.2 i).1) hrD hrate.1 hθD y
    have hprod : Measurable (fun a : HalfArray n =>
        F a * equalLinkCarrierDensity D rate θ y (topRow hn a) * f (appendHalfArray hn a y z)) :=
      (hF.mul (hE.comp (measurable_topRow hn))).mul (hfa y)
    calc
      _ = ∫⁻ a : HalfArray n, unequalLinkCarrierDensity D rate θ z y *
          (F a * equalLinkCarrierDensity D rate θ y (topRow hn a) * f (appendHalfArray hn a y z)) := by
        apply lintegral_congr
        intro a
        rw [show H (appendHalfArray hn a y z) =
          (F a * equalLinkCarrierDensity D rate θ y (topRow hn a)) *
            unequalLinkCarrierDensity D rate θ z y from
          gibbsCarrierDensity_append hn D hI hcoef hzero hentrance rate θ hrate hrD hθD a y z hz]
        ac_rfl
      _ = unequalLinkCarrierDensity D rate θ z y *
          ∫⁻ a : HalfArray n, F a * equalLinkCarrierDensity D rate θ y (topRow hn a) *
            f (appendHalfArray hn a y z) := lintegral_const_mul _ hprod
      _ = _ := by
        rw [lintegral_lowerGibbs_equalLink hn D hI hcoef hzero hentrance rate θ hrate hrD hθD y _ (hfa y)]

  rw [lintegral_densityOn_eq_indicator_mul _ _ (measurableSet_InHalfArray _) _ hH.aemeasurable,
    lintegral_gibbsReference_append hn z (fun a => H a * f a) (hH.mul hf)]
  have hcomp : Measurable (fun p : HalfArray n × Row n =>
      H (appendHalfArray hn p.1 p.2 z) * f (appendHalfArray hn p.1 p.2 z)) :=
    (hH.mul hf).comp ((gibbsArrayEquiv hn).symm.measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  rw [lintegral_lintegral_swap hcomp.aemeasurable]
  simp_rw [hinner]
  exact (lintegral_densityOn_eq_indicator_mul volume _ (measurableSet_unequalFibre z) _
    (aemeasurable_unequalLinkCarrierDensity D hI hcoef hzero hentrance rate θ hrate hrD hθD z hz) _).symm


/-- The same exact adjacent-link sampling identity for an arbitrary upper
mixture supported on the strict positive chamber. -/
theorem lintegral_gibbsLaw_step {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (M : Measure (Row (n + 1))) (hM : M (positiveChamber (n + 1))ᶜ = 0)
    (f : HalfArray (n + 1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂gibbsLaw (by omega : 0 < n + 1) D.a D.b D.eigenfunction (appendParameter rate θ) M) =
      ∫⁻ z, ∫⁻ y, ∫⁻ u, ∫⁻ a, f (appendHalfArray hn a y z)
        ∂densityOn (gibbsReference hn u) {x | InHalfArray x}
          (gibbsDensity hn D.a D.b D.eigenfunction rate)
        ∂equalLevelLink D rate θ y ∂unequalLevelLink D rate θ z ∂M := by
  have hr : StrictMono (appendParameter rate θ) :=
    strictMono_appendParameter rate θ hrate.2.1 (fun i => (hrate.2.2 i).2)
  have hr0 : ∀ i, 0 ≤ appendParameter rate θ i := by
    intro i
    unfold appendParameter
    split_ifs
    · exact (hrate.2.2 _).1
    · exact hrate.1
  have hD : ∀ i, D.IsAdmissibleAt (appendParameter rate θ i) := by
    intro i
    unfold appendParameter
    split_ifs
    · exact hrD _
    · exact hθD
  rw [gibbsLaw, Measure.lintegral_bind
    (measurable_deterministicGibbs (by omega) D hI hcoef hzero hentrance
      (appendParameter rate θ) hr hr0 hD).aemeasurable hf.aemeasurable]
  have hpos : ∀ᵐ z ∂M, z ∈ positiveChamber (n + 1) := by
    rw [ae_iff]
    exact hM
  apply lintegral_congr_ae
  exact hpos.mono fun z hz =>
    lintegral_deterministicGibbs_step hn D hI hcoef hzero hentrance rate θ hrate hrD hθD z hz f hf

end
end MatrixBMDrift
