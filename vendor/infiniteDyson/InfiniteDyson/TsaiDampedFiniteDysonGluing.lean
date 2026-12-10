module

public import InfiniteDyson.TsaiDampedFiniteDysonCutoff

/-! Same-noise coherence and global adapted gluing of the actual damped
finite cutoff equation. Proofs follow the existing checked Dyson cutoff
localization, retaining the supplied filtration and Brownian noises. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
namespace InfiniteDyson

/-- Strong finite Dyson solution with additive linear damping. -/
def FiniteDampedDysonSolution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (B : Particles Ω) (β ell : ℝ) (I : Finset ℤ)
    (x : ℤ → ℝ) (X : Particles Ω) : Prop :=
  (∀ i ∈ I, StronglyAdapted F (X i)) ∧
  ∀ᵐ ω ∂P,
    (∀ i ∈ I, Continuous (fun t => X i t ω)) ∧
    (∀ t i j, i ∈ I → j ∈ I → i < j → X i t ω < X j t ω) ∧
    ∀ i ∈ I, ∀ t : Time,
      IntervalIntegrable (fun s : ℝ => β/2 * finiteDrift I (fun j => X j s.toNNReal ω) i - ell * X i s.toNNReal ω)
        volume 0 (t : ℝ) ∧
      X i t ω = x i + B i t ω + ∫ s in (0 : ℝ)..(t : ℝ),
        β/2 * finiteDrift I (fun j => X j s.toNNReal ω) i - ell * X i s.toNNReal ω

theorem tsaiDampedCutoff_paths_unique_on {ι : Type*} [Fintype ι]
    (β ell δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell ε (Y r.toNNReal) i)
    (T : Time)
    (hagree : ∀ s ≤ T, tsaiDampedCutoffDrift β ell ε (Y s) = tsaiDampedCutoffDrift β ell δ (Y s)) :
    ∀ s ≤ T, X s = Y s := by
  let b := tsaiDampedCutoffDrift (ι := ι) β ell δ
  let c := tsaiDampedCutoffDrift (ι := ι) β ell ε
  let d := fun r : ℝ => b (X r.toNNReal) - c (Y r.toNNReal)
  let D := fun r : ℝ => fun i => ∫ u in (0 : ℝ)..r, d u i
  have hb := tsaiDampedCutoffDrift_vector_lipschitz (ι := ι) β ell δ hδ
  have hc := tsaiDampedCutoffDrift_vector_lipschitz (ι := ι) β ell ε hε
  have hbc (i : ι) : Continuous (fun r : ℝ => b (X r.toNNReal) i) := by
    convert! (continuous_apply i).comp ((hb.continuous.comp hXc).comp continuous_real_toNNReal) using 1
  have hcc (i : ι) : Continuous (fun r : ℝ => c (Y r.toNNReal) i) := by
    convert! (continuous_apply i).comp ((hc.continuous.comp hYc).comp continuous_real_toNNReal) using 1
  have hdc : Continuous d :=
    ((hb.continuous.comp hXc).comp continuous_real_toNNReal).sub
      ((hc.continuous.comp hYc).comp continuous_real_toNNReal)
  have hD (r : ℝ) : HasDerivAt D (d r) r := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi := (continuous_apply i).comp hdc
    exact intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  have hdiff (r : ℝ) (hr : 0 ≤ r) : D r = X r.toNNReal - Y r.toNNReal := by
    funext i
    dsimp only [D, d, Pi.sub_apply]
    rw [intervalIntegral.integral_sub
      ((hbc i).intervalIntegrable _ _) ((hcc i).intervalIntegrable _ _)]
    have hx := hXe r.toNNReal i
    have hy := hYe r.toNNReal i
    rw [Real.coe_toNNReal r hr] at hx hy
    change X r.toNNReal i = x i + B r.toNNReal i + ∫ u in (0 : ℝ)..r, b (X u.toNNReal) i at hx
    change Y r.toNNReal i = x i + B r.toNNReal i + ∫ u in (0 : ℝ)..r, c (Y u.toNNReal) i at hy
    linarith
  have hzero : D 0 = 0 := by ext i; simp [D]
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := D) (f' := d) (K := ((Real.toNNReal (3 * |β| * (Fintype.card ι : ℝ) / δ ^ 2) + ‖ell‖₊ : ℝ≥0) : ℝ))
    (a := 0) (b := (T : ℝ))
    (fun r _ => (hD r).continuousAt.continuousWithinAt)
    (fun r _ => (hD r).hasDerivWithinAt) hzero
    (fun r hr => by
      have hs : r.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
        exact hr.2.le
      rw [hdiff r hr.1]
      change ‖b (X r.toNNReal) - c (Y r.toNNReal)‖ ≤ _
      rw [show c (Y r.toNNReal) = b (Y r.toNNReal) from hagree r.toNNReal hs]
      simpa only [dist_eq_norm] using hb.dist_le_mul (X r.toNNReal) (Y r.toNNReal))
  intro s hs
  have he := hz (s : ℝ) ⟨s.coe_nonneg, hs⟩
  rw [hdiff s s.coe_nonneg, Real.toNNReal_coe] at he
  exact sub_eq_zero.mp he

/-- Nested cutoff solutions agree whenever the finer path stays in the
common separated region. This is the deterministic local coherence step. -/
theorem tsaiDampedCutoff_paths_coherent {ι : Type*} [Fintype ι]
    (β ell δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell ε (Y r.toNNReal) i)
    (T : Time) (hgap : ∀ s ≤ T, ∀ i j, i ≠ j → δ ≤ |Y s i - Y s j|) :
    ∀ s ≤ T, X s = Y s := by
  apply tsaiDampedCutoff_paths_unique_on β ell δ ε hδ hε x B X Y hXc hYc hXe hYe T
  intro s hs
  funext i
  rw [tsaiDampedCutoffDrift_eq_reciprocal_sum β ell ε hε (Y s)
    (fun i j hij => hεδ.trans (hgap s hs i j hij)),
    tsaiDampedCutoffDrift_eq_reciprocal_sum β ell δ hδ (Y s) (hgap s hs)]

/-- Coherence can be checked on the coarser path alone. This form permits
localization by that path's exit time, with no prior control of the finer path. -/
theorem tsaiDampedCutoff_paths_coherent_of_coarse_gap {ι : Type*} [Fintype ι]
    (β ell δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell ε (Y r.toNNReal) i)
    (T : Time) (hgap : ∀ s ≤ T, ∀ i j, i ≠ j → δ ≤ |X s i - X s j|) :
    ∀ s ≤ T, X s = Y s := by
  have h := tsaiDampedCutoff_paths_unique_on β ell ε δ hε hδ x B Y X hYc hXc hYe hXe T
    (fun s hs => by
      ext i
      rw [tsaiDampedCutoffDrift_eq_reciprocal_sum β ell δ hδ (X s) (hgap s hs),
        tsaiDampedCutoffDrift_eq_reciprocal_sum β ell ε hε (X s)
          (fun i j hij => hεδ.trans (hgap s hs i j hij))])
  exact fun s hs => (h s hs).symm


theorem tsaiDampedCutoff_paths_coherent_before_exit {ι : Type*} [Fintype ι]
    (β ell δ ε R : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (x : ι → ℝ) (B X Y : Time → ι → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXe : ∀ T i, X T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal) i)
    (hYe : ∀ T i, Y T i = x i + B T i +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell ε (Y r.toNNReal) i)
    (t : Time) (ht : (t : WithTop Time) < dysonCutoffExit δ R X) : X t = Y t := by
  apply tsaiDampedCutoff_paths_coherent_of_coarse_gap β ell δ ε hδ hε hεδ x B X Y hXc hYc hXe hYe t
    (fun s hs i j hij => (dysonCutoffExit_controls δ R X s
      (lt_of_le_of_lt (by exact_mod_cast hs) ht)).2 i j hij |>.le) t le_rfl


structure TsaiDampedCutoffFamily {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (B : Particles Ω)
    (I : Finset ℤ) (β ell : ℝ) (x : ℤ → ℝ) (δ : ℕ → ℝ)
    (Z : ℕ → Particles Ω) : Prop where
  strong : ∀ n, StrongFor P B (Z n)
  adapted : ∀ n i, StronglyAdapted F (Z n i)
  padded : ∀ n i, i ∉ I → ∀ t ω, Z n i t ω = x i
  continuous : ∀ᵐ ω ∂P, ∀ n i, Continuous (fun t => Z n i t ω)
  equation : ∀ᵐ ω ∂P, ∀ n (i : I) T, Z n i T ω = x i + B i T ω +
    ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell (δ n)
      (fun j : I => Z n j r.toNNReal ω) i


theorem exists_moment_controlled_tsaiDampedCutoff_family
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell : ℝ) (x : ℤ → ℝ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ Z : ℕ → Time → Ω → Fin I.card → ℝ,
      TsaiDampedCutoffFamily P F B I β ell x δ (fun n => finiteCutoffPad I x (Z n)) ∧
      (∀ n, StronglyAdapted F (Z n)) ∧
      (∀ n, ∀ᵐ ω ∂P, Continuous (fun t => Z n t ω)) ∧
      (∀ n t, MemLp (Z n t) 2 P) ∧
      (∀ n T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖Z n t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ n, ∀ᵐ ω ∂P, ∀ T i, Z n T ω i = x (I.equivFin.symm i) + B (I.equivFin.symm i) T ω +
        ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell (δ n) (Z n r.toNNReal ω) i) := by
  classical
  let e := I.equivFin
  let G := hB.jointNaturalFiltration
  have hBG := hB.on_jointNaturalFiltration
  have hex (n : ℕ) := exists_tsaiDampedCutoff_fin I.card β ell (δ n) (hδ n)
    (fun k => B (e.symm k)) (fun k => (hB.1 (e.symm k)).1) G
    (fun k => hBG.stronglyAdapted (e.symm k)) (fun k => hBG.increment_indep_past (e.symm k))
    (fun k => x (e.symm k))
  choose Z hZa hZc hZ2 hcap _hZi hZe using hex
  have hZaF (n : ℕ) : StronglyAdapted F (Z n) := fun t =>
    (hZa n t).mono (hB.jointNaturalFiltration_le t)
  refine ⟨Z, ?_, hZaF, hZc, hZ2, hcap, hZe⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n i t
    by_cases hi : i ∈ I
    · have hm := (continuous_apply (e ⟨i, hi⟩)).comp_stronglyMeasurable (hZa n t)
      have hh := hm.measurable.mono (hB.jointNaturalFiltration_le_augmentedBrownianPast t) le_rfl
      have heq : finiteCutoffPad I x (Z n) i t = (fun ω => Z n t ω (e ⟨i, hi⟩)) :=
        funext fun ω => finiteCutoffPad_active I x (Z n) ⟨i, hi⟩ t ω
      rw [heq]
      exact hh
    · have heq : finiteCutoffPad I x (Z n) i t = (fun _ => x i) := by
        funext ω
        simp only [finiteCutoffPad, dite_eq_right hi]
      rw [heq]
      exact (measurable_const : @Measurable Ω ℝ (augmentedBrownianPast P B t) _ (fun _ => x i))
  · intro n i t
    by_cases hi : i ∈ I
    · have heq : finiteCutoffPad I x (Z n) i t = (fun ω => Z n t ω (e ⟨i, hi⟩)) :=
        funext fun ω => finiteCutoffPad_active I x (Z n) ⟨i, hi⟩ t ω
      rw [heq]
      exact (continuous_apply (e ⟨i, hi⟩)).comp_stronglyMeasurable (hZaF n t)
    · have heq : finiteCutoffPad I x (Z n) i t = (fun _ => x i) := by
        funext ω
        simp only [finiteCutoffPad, dite_eq_right hi]
      rw [heq]
      exact (stronglyMeasurable_const : StronglyMeasurable[F t] (fun _ : Ω => x i))
  · intro n i hi t ω
    simp only [finiteCutoffPad, dite_eq_right hi]
  · filter_upwards [ae_all_iff.mpr hZc] with ω hc
    intro n i
    by_cases hi : i ∈ I
    · simpa only [finiteCutoffPad, dite_eq_left hi, Function.comp_def] using
        (continuous_apply (e ⟨i, hi⟩)).comp (hc n)
    · simpa only [finiteCutoffPad, dite_eq_right hi] using (continuous_const : Continuous (fun _ : Time => x i))
  · filter_upwards [ae_all_iff.mpr hZe] with ω he
    intro n i T
    simp only [finiteCutoffPad_active]
    simp_rw [tsaiDampedCutoffDrift_equiv]
    have hh := he n T (e i)
    simp only [e, Equiv.symm_apply_apply] at hh
    convert! hh using 1


theorem TsaiDampedCutoffFamily.finiteDysonSolution_of_exit_exhaustion
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} {I : Finset ℤ} {β ell : ℝ} {x : ℤ → ℝ}
    {δ : ℕ → ℝ} {Z : ℕ → Particles Ω}
    (hZ : TsaiDampedCutoffFamily P F B I β ell x δ Z)
    (hB : BrownianFamily P F B) (hδ : ∀ n, 0 < δ n) (hδmono : Antitone δ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (R : ℕ → ℝ)
    (hexit : ∀ᵐ ω ∂P, ∀ T : Time, ∃ n,
      (T : WithTop Time) < dysonCutoffExit (δ n) (R n) (fun t (i : I) => Z n i t ω)) :
    StrongFor P B (dysonCutoffGlue Z) ∧
      FiniteDampedDysonSolution P F B β ell I x (dysonCutoffGlue Z) := by
  classical
  refine ⟨dysonCutoffGlue_strongFor P B Z hZ.strong, ?_⟩
  refine ⟨fun i _ => (dysonCutoffGlue_stronglyAdapted F Z hZ.adapted i), ?_⟩
  filter_upwards [hZ.continuous, hZ.equation, hexit,
    ae_all_iff.mpr (fun i => (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)]
    with ω hc he hex hz
  let X := dysonCutoffGlue Z
  have hlocal (T : Time) : ∃ n,
      (T : WithTop Time) < dysonCutoffExit (δ n) (R n) (fun t (i : I) => Z n i t ω) ∧
      ∀ i, ∀ s ≤ T, X i s ω = Z n i s ω := by
    obtain ⟨n, hn⟩ := hex T
    refine ⟨n, hn, dysonCutoffGlue_eq_of_eventually Z ω n T ?_⟩
    intro k hnk i s hs
    by_cases hi : i ∈ I
    · have hcoh := tsaiDampedCutoff_paths_coherent_before_exit β ell (δ n) (δ k) (R n)
        (hδ n) (hδ k) (hδmono hnk) (fun j : I => x j) (fun t (j : I) => B j t ω)
        (fun t (j : I) => Z n j t ω) (fun t (j : I) => Z k j t ω)
        (continuous_pi fun j => hc n j) (continuous_pi fun j => hc k j)
        (fun t j => he n j t) (fun t j => he k j t) s
        (lt_of_le_of_lt (by exact_mod_cast hs) hn)
      exact (congrFun hcoh ⟨i, hi⟩).symm
    · rw [hZ.padded k i hi, hZ.padded n i hi]
  have hXc (i : ℤ) : Continuous (fun t => X i t ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n, _hn, heq⟩ := hlocal (t + 1)
    apply (hc n i).continuousAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show t < t + 1 by simp)] with s hs
    exact heq i s hs.le
  have hX0 (i : ℤ) (hi : i ∈ I) : X i 0 ω = x i := by
    obtain ⟨n, _hn, heq⟩ := hlocal 0
    rw [heq i 0 le_rfl, he n ⟨i, hi⟩ 0]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, hz, add_zero]
  have hne (t : Time) (i j : ℤ) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
      X i t ω ≠ X j t ω := by
    obtain ⟨n, hn, heq⟩ := hlocal t
    have hg := (dysonCutoffExit_controls (δ n) (R n)
      (fun t (i : I) => Z n i t ω) t hn).2 ⟨i, hi⟩ ⟨j, hj⟩
      (fun hh => hij (congrArg Subtype.val hh))
    rw [← heq i t le_rfl, ← heq j t le_rfl] at hg
    intro hh
    rw [hh, sub_self, abs_zero] at hg
    linarith [hδ n]
  have hXo := strictMonoOn_of_continuous_no_collision I (fun i t => X i t ω)
    (fun i _ => hXc i) (by
      intro i hi j hj hij
      change X i 0 ω < X j 0 ω
      rw [hX0 i hi, hX0 j hj]
      exact hx hi hj hij) hne
  refine ⟨fun i _ => hXc i, fun t i j hi hj hij => hXo t hi hj hij, ?_⟩
  intro i hi T
  have hdc := continuous_finiteDrift I (fun t j => X j t ω)
    (fun j _ => hXc j) (fun t j k hj hk hjk => hXo t hj hk hjk) hi
  have hdr : Continuous (fun r : ℝ => β / 2 * finiteDrift I (fun j => X j r.toNNReal ω) i - ell * X i r.toNNReal ω) :=
    ((hdc.const_mul (β / 2)).sub ((hXc i).const_mul ell)).comp continuous_real_toNNReal
  refine ⟨hdr.intervalIntegrable _ _, ?_⟩
  obtain ⟨n, hn, heq⟩ := hlocal T
  have hid : (∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell (δ n)
      (fun j : I => Z n j r.toNNReal ω) ⟨i, hi⟩) =
      ∫ r in (0 : ℝ)..(T : ℝ), β / 2 * finiteDrift I (fun j => X j r.toNNReal ω) i - ell * X i r.toNNReal ω := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le T.coe_nonneg] at hr
    have hs : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
      exact hr.2
    have hg := (dysonCutoffExit_controls (δ n) (R n)
      (fun t (i : I) => Z n i t ω) r.toNNReal
      (lt_of_le_of_lt (by exact_mod_cast hs) hn)).2
    simp_rw [← heq _ _ hs]
    exact tsaiDampedCutoffDrift_eq_finiteDrift I β ell (δ n) (hδ n)
      (fun j => X j r.toNNReal ω)
      (fun j hj k hk hjk => by
        simpa only [heq _ _ hs] using
          (hg ⟨j, hj⟩ ⟨k, hk⟩ (fun hh => hjk (congrArg Subtype.val hh))).le) ⟨i, hi⟩
  change X i T ω = x i + B i T ω +
    ∫ r in (0 : ℝ)..(T : ℝ), β / 2 * finiteDrift I (fun j => X j r.toNNReal ω) i - ell * X i r.toNNReal ω
  rw [heq i T le_rfl, he n ⟨i, hi⟩ T, hid]



theorem TsaiDampedCutoffFamily.finiteDampedDysonSolution_of_exit_probability
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} {I : Finset ℤ} {β ell : ℝ} {x : ℤ → ℝ}
    {δ : ℕ → ℝ} {Z : ℕ → Particles Ω}
    (hZ : TsaiDampedCutoffFamily P F B I β ell x δ Z)
    (hB : BrownianFamily P F B) (hδ : ∀ n, 0 < δ n) (hδmono : Antitone δ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (R : ℕ → ℝ)
    (hprob : ∀ k : ℕ, Tendsto (fun n => P.real {ω | dysonCutoffExit (δ n) (R n)
      (fun t (i : I) => Z n i t ω) ≤ ((k : Time) : WithTop Time)}) atTop (𝓝 0)) :
    StrongFor P B (dysonCutoffGlue Z) ∧
      FiniteDampedDysonSolution P F B β ell I x (dysonCutoffGlue Z) :=
  hZ.finiteDysonSolution_of_exit_exhaustion hB hδ hδmono hx R
    (ae_exit_exhaustion_of_probability_tendsto_zero _ hprob)

end InfiniteDyson
