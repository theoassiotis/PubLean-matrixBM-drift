module

public import MatrixBMDrift.BesqZeroPotential
public import MatrixBMDrift.MarkovHistory
import MatrixBMDrift.NonnegativeCrossingBound
import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

private theorem HasMarkovLaw.setLIntegral_transition {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {X : Time → Ω → E}
    {Q : MarkovSemigroup E} (h : HasMarkovLaw P X Q) {s t : Time} (hst : s ≤ t)
    (A : Set Ω) (hA : MeasurableSet[naturalPast X s] A) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in A, f (X t ω) ∂P) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂Q.kernel (t-s) (X s ω)) ∂P := by
  let _ := Q.isMarkov (t-s)
  rw [← lintegral_map hf (h.2.1 t), h.restrict_map_eq_bind hst A hA,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_map hf.lintegral_kernel (h.2.1 s)]

noncomputable def cappedBesqPotentialProcess {Ω : Type*} (ν C : ℝ) (X : Time → Ω → ℝ)
    (t : Time) (ω : Ω) : ℝ :=
  (ENNReal.ofReal (Real.exp (-(t : ℝ))) * min (besqZeroPotential ν (X t ω)) (ENNReal.ofReal C)).toReal

private theorem besqZeroPotential_discounted_cap {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (C : ℝ≥0∞) (t : Time) : ENNReal.ofReal (Real.exp (-(t : ℝ))) *
      (∫⁻ y, min (besqZeroPotential ν y) C ∂besqTransition ν t x) ≤
      min (besqZeroPotential ν x) C := by
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with ht | ht
  · subst t
    rw [besqTransition_zero, Kernel.id_apply, lintegral_dirac' _
      ((measurable_besqZeroPotential ν).min measurable_const)]
    simp
  · let _ := isMarkovKernel_besqTransition hν t
    apply le_min
    · refine le_trans ?_ (besqZeroPotential_excessive hν hx t ht)
      gcongr with y
      exact min_le_left _ _
    · have hc : ENNReal.ofReal (Real.exp (-(t : ℝ))) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property))
      calc
        _ ≤ ENNReal.ofReal (Real.exp (-(t : ℝ))) * (∫⁻ _ : ℝ, C ∂besqTransition ν t x) := by
          gcongr with y
          exact min_le_right _ _
        _ ≤ C := by
          rw [lintegral_const, measure_univ, mul_one]
          calc
            _ ≤ 1 * C := by gcongr
            _ = C := one_mul _

/-- Capping the potential preserves the discounted supermartingale inequality.
This statement uses deterministic-time natural-history events and works even
when the BESQ process starts from the singular state zero. -/
theorem HasMarkovLaw.cappedBesqPotential_setIntegral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Time → Ω → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (h : HasMarkovLaw P X (besqMarkovSemigroup ν hν)) (hX : ∀ t ω, 0 ≤ X t ω)
    (C : ℝ) {s t : Time} (hst : s ≤ t) (A : Set Ω)
    (hA : MeasurableSet[naturalPast X s] A) :
    (∫ ω in A, cappedBesqPotentialProcess ν C X t ω ∂P) ≤
      ∫ ω in A, cappedBesqPotentialProcess ν C X s ω ∂P := by
  let _ := h.1
  let f : ℝ → ℝ≥0∞ := fun x => min (besqZeroPotential ν x) (ENNReal.ofReal C)
  let w (t : Time) := ENNReal.ofReal (Real.exp (-(t : ℝ)))
  let Z (t : Time) (ω : Ω) := w t * f (X t ω)
  have hf : Measurable f := (measurable_besqZeroPotential ν).min measurable_const
  have hZm (t : Time) : Measurable (Z t) := measurable_const.mul (hf.comp (h.2.1 t))
  have hw (t : Time) : w t ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property))
  have hZ0 (t : Time) (ω : Ω) : Z t ω ≤ ENNReal.ofReal C := by
    calc
      _ ≤ 1 * f (X t ω) := by dsimp only [Z]; gcongr; exact hw t
      _ ≤ _ := by simp only [one_mul, f, min_le_right]
  have hZfin t : ∀ᵐ ω ∂P.restrict A, Z t ω < ∞ :=
    Eventually.of_forall fun ω => (hZ0 t ω).trans_lt ENNReal.ofReal_lt_top
  have hSfin : (∫⁻ ω in A, Z s ω ∂P) ≠ ∞ := by
    apply ne_of_lt
    refine (lintegral_mono (hZ0 s)).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  change (∫ ω in A, (Z t ω).toReal ∂P) ≤ ∫ ω in A, (Z s ω).toReal ∂P
  rw [integral_toReal (hZm t).aemeasurable (hZfin t),
    integral_toReal (hZm s).aemeasurable (hZfin s)]
  apply ENNReal.toReal_mono hSfin
  change (∫⁻ ω in A, w t * f (X t ω) ∂P) ≤ ∫⁻ ω in A, w s * f (X s ω) ∂P
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    h.setLIntegral_transition hst A hA hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  have hsplit : w t = w s * w (t-s) := by
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, NNReal.coe_sub hst]
    congr 2
    ring
  change w t * (∫⁻ y, f y ∂besqTransition ν (t-s) (X s ω)) ≤ w s * f (X s ω)
  rw [hsplit, mul_assoc]
  gcongr
  exact besqZeroPotential_discounted_cap hν (hX s ω) _ (t-s)

/-- A continuous nonnegative process with the actual ordinary BESQ kernel
cannot reach zero in a compact window bounded away from time zero. -/
theorem HasMarkovLaw.ae_besq_pos_on_window {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Time → Ω → ℝ} {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (h : HasMarkovLaw P X (besqMarkovSemigroup ν hν)) (hX : ∀ t ω, 0 ≤ X t ω)
    (hstart : ∀ᵐ ω ∂P, X 0 ω = x) (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    {a b : Time} (ha : 0 < a) (hab : a ≤ b) : ∀ᵐ ω ∂P, ∀ t ∈ Icc a b, 0 < X t ω := by
  let _ := h.1
  let I := Icc a b
  let _ : Nonempty I := ⟨⟨a, le_rfl, hab⟩⟩
  obtain ⟨d, hd⟩ := exists_dense_seq I
  let q : ℕ → Time := fun i => (d i).val
  let ℱ : Filtration Time (inferInstance : MeasurableSpace Ω) :=
    ⟨naturalPast X, fun _ _ hst => iSup_le fun r =>
      le_iSup_of_le ⟨r.val, r.property.trans hst⟩ le_rfl, naturalPast_le X h.2.1⟩
  let F := besqZeroPotential ν
  have hF : Measurable F := measurable_besqZeroPotential ν
  let U := ∫⁻ ω, F (X a ω) ∂P
  have hU : U < ∞ := by
    dsimp only [U]
    rw [← lintegral_map hF (h.2.1 a), h.map_eq_kernel hstart a]
    exact lintegral_besqTransition_besqZeroPotential_lt_top hν hx a ha
  let S : Set Ω := {ω | Continuous (fun t => X t ω) ∧ ∃ t ∈ I, X t ω = 0}
  have hbound (n : ℕ) : P S ≤ ENNReal.ofReal (U.toReal / ((n : ℝ) + 1)) := by
    let c : ℝ := (n : ℝ) + 1
    let C := Real.exp (b : ℝ) * c
    have hc : 0 < c := by dsimp [c]; positivity
    have hC : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) hc.le
    let Y := cappedBesqPotentialProcess ν C X
    let Z (t : Time) (ω : Ω) := ENNReal.ofReal (Real.exp (-(t : ℝ))) *
      min (F (X t ω)) (ENNReal.ofReal C)
    have hZm (t : Time) : Measurable[ℱ t] (Z t) :=
      measurable_const.mul ((hF.comp (measurable_naturalPast X le_rfl)).min measurable_const)
    have hY0 (t : Time) : 0 ≤ᵐ[P] Y t := Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    have hW (t : Time) : ENNReal.ofReal (Real.exp (-(t : ℝ))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property))
    have hCap (t : Time) (ω : Ω) : Z t ω ≤ ENNReal.ofReal C := by
      calc
        _ ≤ 1 * min (F (X t ω)) (ENNReal.ofReal C) := by dsimp only [Z]; gcongr; exact hW t
        _ ≤ _ := by simp only [one_mul, min_le_right]
    have hYi (t : Time) : Integrable (Y t) P := by
      apply Integrable.of_bound (C := C) ((hZm t).ennreal_toReal.mono (ℱ.le t) le_rfl).aestronglyMeasurable
      apply Eventually.of_forall
      intro ω
      change ‖(Z t ω).toReal‖ ≤ C
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.toReal_ofReal hC]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCap t ω)
    have hMean : (∫ ω, Y a ω ∂P) ≤ U.toReal := by
      change (∫ ω, (Z a ω).toReal ∂P) ≤ _
      rw [integral_toReal ((hZm a).mono (ℱ.le a) le_rfl).aemeasurable
        (Eventually.of_forall fun ω => (hCap a ω).trans_lt ENNReal.ofReal_lt_top)]
      apply ENNReal.toReal_mono hU.ne
      apply lintegral_mono
      intro ω
      calc
        _ ≤ 1 * min (F (X a ω)) (ENNReal.ofReal C) := by dsimp only [Z]; gcongr; exact hW a
        _ ≤ _ := by simp only [one_mul, min_le_left]
    have hCross := countable_deterministic_crossing_bound ℱ Y a q (fun i => (d i).property.1)
      (fun t => (hZm t).ennreal_toReal) hYi hY0
      (fun s t hst A hA => h.cappedBesqPotential_setIntegral_le hν hX C hst A hA) hc
    refine (measure_mono ?_).trans (hCross.trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hMean hc.le)))
    rintro ω ⟨hco, t, ht, hz⟩
    obtain ⟨ε, hε, hlarge⟩ := exists_besqZeroPotential_lt_of_lt_top hν
      (b := ENNReal.ofReal C) ENNReal.ofReal_lt_top
    have hOpen : IsOpen {u : I | X u ω < ε} :=
      isOpen_lt (hco.comp continuous_subtype_val) continuous_const
    obtain ⟨i, hi⟩ := hd.exists_mem_open hOpen ⟨⟨t, ht⟩, by simpa only [mem_ofPred_eq, hz] using hε⟩
    refine ⟨i, ?_⟩
    have hlarge' : ENNReal.ofReal C ≤ F (X (q i) ω) := (hlarge _ (le_of_lt hi)).le
    change c ≤ (Z (q i) ω).toReal
    rw [show Z (q i) ω = ENNReal.ofReal (Real.exp (-(q i : ℝ))) * ENNReal.ofReal C from by
      dsimp only [Z]; rw [min_eq_right hlarge'], ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hC]
    have hbq : (q i : ℝ) ≤ b := (d i).property.2
    have hexp : 1 ≤ Real.exp (-(q i : ℝ)) * Real.exp (b : ℝ) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith)
    dsimp only [C]
    rw [← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hc.le
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (U.toReal / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop hn)
  have hS : P S = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hbound)) bot_le
  have hSae : ∀ᵐ ω ∂P, ω ∉ S := by
    apply ae_iff.mpr
    change P Sᶜᶜ = 0
    simpa only [compl_compl] using hS
  filter_upwards [hCont, hSae] with ω hcω hω t ht
  refine lt_of_le_of_ne (hX t ω) ?_
  intro he
  exact hω ⟨hcω, t, ht, he.symm⟩

/-- Almost-sure simultaneous positivity at every positive time for the
ordinary BESQ kernel and continuous nonnegative paths. -/
theorem HasMarkovLaw.ae_besq_pos_at_all_positive_times {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Time → Ω → ℝ} {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (h : HasMarkovLaw P X (besqMarkovSemigroup ν hν)) (hX : ∀ t ω, 0 ≤ X t ω)
    (hstart : ∀ᵐ ω ∂P, X 0 ω = x) (hCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t > 0, 0 < X t ω := by
  let b (n : ℕ) : Time := (n : Time) + 1
  let a (n : ℕ) : Time := (b n)⁻¹
  have hb (n : ℕ) : 1 ≤ b n := le_add_of_nonneg_left (show 0 ≤ (n : Time) from zero_le)
  have ha (n : ℕ) : 0 < a n := inv_pos.mpr (zero_lt_one.trans_le (hb n))
  have hab (n : ℕ) : a n ≤ b n := by
    have h₁ : a n ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one (hb n)
    exact h₁.trans (hb n)
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t ∈ Icc (a n) (b n), 0 < X t ω :=
    ae_all_iff.mpr fun n => h.ae_besq_pos_on_window hν hx hX hstart hCont (ha n) (hab n)
  filter_upwards [hall] with ω hω t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (max t t⁻¹)
  have hnb : (n : Time) ≤ b n := by dsimp [b]; exact le_add_of_nonneg_right zero_le_one
  have hUpper : t ≤ b n := (le_max_left _ _).trans (hn.trans hnb)
  have hLower : a n ≤ t := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ht) ((le_max_right t t⁻¹).trans (hn.trans hnb))
  exact hω n t ⟨hLower, hUpper⟩

end MatrixBMDrift
