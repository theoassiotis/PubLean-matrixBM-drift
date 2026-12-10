module

public import InfiniteDyson.AffineKernel
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Spatial affine changes of the finite time-slice reference measure in
Assiotis–Li, Proposition 3.10 and Theorem 7.1, arXiv:2609.26386v1. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfiniteDyson

noncomputable section

/-- Relabel time slices and apply the corresponding spatial affine maps. -/
def spaceTimeAffineEquiv {J J' : Finset ℝ} (τ : J ≃ J')
    (a c : J → ℝ) (ha : ∀ t, 0 < a t) : (J' × ℝ) ≃ᵐ (J × ℝ) where
  toFun p := (τ.symm p.1, a (τ.symm p.1) * p.2 + c (τ.symm p.1))
  invFun p := (τ p.1, (p.2 - c p.1) / a p.1)
  left_inv p := by
    apply Prod.ext
    · simp
    · simp only [add_sub_cancel_right]
      exact mul_div_cancel_left₀ _ (ha _).ne'
  right_inv p := by
    apply Prod.ext
    · simp
    · simp only [Equiv.symm_apply_apply]
      rw [mul_comm, div_mul_cancel₀ _ (ha _).ne', sub_add_cancel]
  measurable_toFun :=
    ((measurable_of_countable τ.symm).comp measurable_fst).prodMk
      ((((measurable_of_countable (a ∘ τ.symm)).comp measurable_fst).mul measurable_snd).add
        ((measurable_of_countable (c ∘ τ.symm)).comp measurable_fst))
  measurable_invFun :=
    ((measurable_of_countable τ).comp measurable_fst).prodMk
      ((measurable_snd.sub ((measurable_of_countable c).comp measurable_fst)).div
        ((measurable_of_countable a).comp measurable_fst))

@[simp]
theorem spaceTimeAffineEquiv_apply {J J' : Finset ℝ} (τ : J ≃ J')
    (a c : J → ℝ) (ha : ∀ t, 0 < a t) (p : J' × ℝ) :
    spaceTimeAffineEquiv τ a c ha p =
      (τ.symm p.1, a (τ.symm p.1) * p.2 + c (τ.symm p.1)) := rfl

@[simp]
theorem spaceTimeAffineEquiv_symm_apply {J J' : Finset ℝ} (τ : J ≃ J')
    (a c : J → ℝ) (ha : ∀ t, 0 < a t) (p : J × ℝ) :
    (spaceTimeAffineEquiv τ a c ha).symm p = (τ p.1, (p.2 - c p.1) / a p.1) := rfl

/-- Apply the same measurable equivalence to each correlation variable. -/
def spaceTimeAffineTupleEquiv {J J' : Finset ℝ} (τ : J ≃ J')
    (a c : J → ℝ) (ha : ∀ t, 0 < a t) (n : ℕ) :
    (Fin n → J' × ℝ) ≃ᵐ (Fin n → J × ℝ) :=
  MeasurableEquiv.piCongrRight (fun _ => spaceTimeAffineEquiv τ a c ha)

@[simp]
theorem spaceTimeAffineTupleEquiv_apply {J J' : Finset ℝ} (τ : J ≃ J')
    (a c : J → ℝ) (ha : ∀ t, 0 < a t) (n : ℕ) (p : Fin n → J' × ℝ) (i : Fin n) :
    spaceTimeAffineTupleEquiv τ a c ha n p i = spaceTimeAffineEquiv τ a c ha (p i) := rfl

private theorem map_volume_affine {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (volume : Measure ℝ).map (fun x => a * x + c) =
      ENNReal.ofReal a⁻¹ • volume := by
  have hf : Measurable (fun x : ℝ => x * a) := measurable_id.mul_const _
  have hg : Measurable (fun x : ℝ => x + c) := measurable_id.add_const _
  have he : (fun x : ℝ => a * x + c) = (fun x : ℝ => x + c) ∘ (fun x : ℝ => x * a) := by
    funext x
    simp [mul_comm]
  rw [he, ← Measure.map_map hg hf, Real.map_volume_mul_right ha.ne',
    abs_of_pos (inv_pos.mpr ha), Measure.map_smul, (measurePreserving_add_right volume c).map_eq]
  exact hg.aemeasurable

private theorem map_spaceTimeAffineEquiv_dirac_prod {J J' : Finset ℝ} (τ : J ≃ J')
    (a c : J → ℝ) (ha : ∀ t, 0 < a t) (t : J') :
    ((Measure.dirac t).prod volume).map (spaceTimeAffineEquiv τ a c ha) =
      ENNReal.ofReal (a (τ.symm t))⁻¹ • ((Measure.dirac (τ.symm t)).prod volume) := by
  let e := spaceTimeAffineEquiv τ a c ha
  let h := fun x : ℝ => a (τ.symm t) * x + c (τ.symm t)
  have hh : Measurable h := (measurable_id.const_mul _).add_const _
  have he : (e : J' × ℝ → J × ℝ) ∘ Prod.mk t = Prod.mk (τ.symm t) ∘ h := rfl
  rw [Measure.dirac_prod, Measure.map_map e.measurable measurable_prodMk_left, he,
    ← Measure.map_map measurable_prodMk_left hh, map_volume_affine (ha _) _,
    Measure.map_smul, ← Measure.dirac_prod]
  exact measurable_prodMk_left.aemeasurable

private theorem withDensity_dirac_prod_fst {J : Finset ℝ} (w : J → ℝ≥0∞) (t : J) :
    ((Measure.dirac t).prod (volume : Measure ℝ)).withDensity (fun p : J × ℝ => w p.1) =
      w t • ((Measure.dirac t).prod (volume : Measure ℝ)) := by
  rw [← withDensity_const]
  apply withDensity_congr_ae
  rw [Measure.dirac_prod]
  change ∀ᵐ p ∂(volume.map (Prod.mk t)), w p.1 = w t
  have hw : Measurable (fun p : J × ℝ => w p.1) := (measurable_of_countable w).comp measurable_fst
  exact (ae_map_iff (f := Prod.mk t) (p := fun p : J × ℝ => w p.1 = w t)
    measurable_prodMk_left.aemeasurable (measurableSet_eq_fun hw measurable_const)).2
    (Eventually.of_forall fun _ => rfl)

/-- Counting time is unchanged, and the spatial Jacobian is the inverse
positive affine scale of the target slice. -/
theorem map_spaceTimeAffineEquiv_count_prod_volume {J J' : Finset ℝ} (τ : J ≃ J')
    (a c : J → ℝ) (ha : ∀ t, 0 < a t) :
    ((Measure.count : Measure J').prod (volume : Measure ℝ)).map (spaceTimeAffineEquiv τ a c ha) =
      ((Measure.count : Measure J).prod (volume : Measure ℝ)).withDensity
        (fun p : J × ℝ => ENNReal.ofReal (a p.1)⁻¹) := by
  rw [Measure.count, Measure.count, Measure.prod_sum_left, Measure.prod_sum_left,
    Measure.map_sum (spaceTimeAffineEquiv τ a c ha).measurable.aemeasurable, withDensity_sum]
  simp_rw [map_spaceTimeAffineEquiv_dirac_prod τ a c ha]
  simp_rw [withDensity_dirac_prod_fst (J := J) (fun t => ENNReal.ofReal (a t)⁻¹)]
  ext s hs
  simp only [Measure.sum_apply _ hs]
  exact τ.symm.tsum_eq (fun t : J =>
    (ENNReal.ofReal (a t)⁻¹ • ((Measure.dirac t).prod (volume : Measure ℝ))) s)

private theorem lintegral_fin_prod {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    (n : ℕ) (f : Fin n → A → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → A, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    let g := fun (q : A × (Fin n → A)) => f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i)
    have hg : Measurable g := (hf 0).comp measurable_fst |>.mul
      (Finset.measurable_fun_prod _ fun i _ => (hf i.succ).comp ((measurable_pi_apply i).comp measurable_snd))
    have he (x : Fin (n + 1) → A) : g (e x) = ∏ i, f i (x i) := by
      change f 0 (x 0) * (∏ i : Fin n, f i.succ (x i.succ)) = _
      rw [Fin.prod_univ_succ]
    calc
      _ = ∫⁻ x, g (e x) ∂Measure.pi (fun _ => μ) := by simp only [he]
      _ = ∫⁻ q, g q ∂μ.prod (Measure.pi fun _ => μ) := hmp.lintegral_comp hg
      _ = (∫⁻ x, f 0 x ∂μ) * ∫⁻ y : Fin n → A, ∏ i : Fin n, f i.succ (y i)
          ∂Measure.pi (fun _ => μ) := by
        unfold g
        apply lintegral_prod_mul (g := fun y : Fin n → A => ∏ i : Fin n, f i.succ (y i))
          (hf 0).aemeasurable
        exact (Finset.measurable_fun_prod _ fun i _ => (hf i.succ).comp
          (measurable_pi_apply i)).aemeasurable
      _ = _ := by rw [ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

private theorem pi_withDensity_const_family {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] (w : A → ℝ≥0∞) (hw : Measurable w)
    [SigmaFinite (μ.withDensity w)] (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ.withDensity w) =
      (Measure.pi fun _ : Fin n => μ).withDensity (fun p : Fin n → A => ∏ i, w (p i)) := by
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (.univ_pi hS), ← lintegral_indicator (.univ_pi hS)]
  have he (p : Fin n → A) : (Set.univ.pi S).indicator (fun p => ∏ i, w (p i)) p =
      ∏ i, (S i).indicator w (p i) := by
    by_cases hp : p ∈ Set.univ.pi S
    · rw [indicator_of_mem hp]
      apply Finset.prod_congr rfl
      intro i _
      rw [indicator_of_mem (hp i (mem_univ i))]
    · rw [indicator_of_notMem hp]
      have h : ∃ i, p i ∉ S i := by simpa [mem_univ_pi] using hp
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [he, lintegral_fin_prod μ n _ (fun i => hw.indicator (hS i)),
    lintegral_indicator (hS _), withDensity_apply _ (hS _)]

/-- Change of variables for the correlation reference measure, including all
mixed time assignments and zero correlation degree. -/
theorem map_spaceTimeReference_affine {J J' : Finset ℝ} (τ : J ≃ J')
    (a c : J → ℝ) (ha : ∀ t, 0 < a t) (n : ℕ) :
    (spaceTimeReference J' n).map (spaceTimeAffineTupleEquiv τ a c ha n) =
      (spaceTimeReference J n).withDensity
        (fun p : Fin n → J × ℝ => ∏ i, ENNReal.ofReal (a (p i).1)⁻¹) := by
  let μ := (Measure.count : Measure J).prod (volume : Measure ℝ)
  let ν := (Measure.count : Measure J').prod (volume : Measure ℝ)
  let e := spaceTimeAffineEquiv τ a c ha
  let w := fun p : J × ℝ => ENNReal.ofReal (a p.1)⁻¹
  have : SigmaFinite (ν.map e) := e.sigmaFinite_map
  have he : ν.map e = μ.withDensity w := map_spaceTimeAffineEquiv_count_prod_volume τ a c ha
  have : SigmaFinite (μ.withDensity w) := he ▸ (inferInstance : SigmaFinite (ν.map e))
  change (Measure.pi fun _ : Fin n => ν).map (fun p i => e (p i)) =
    (Measure.pi fun _ : Fin n => μ).withDensity (fun p => ∏ i, w (p i))
  rw [Measure.pi_map_pi (fun _ => e.measurable.aemeasurable), he]
  have hw : Measurable w := ((measurable_of_countable (fun t : J => ENNReal.ofReal (a t)⁻¹))).comp
    measurable_fst
  exact pi_withDensity_const_family μ w hw n

/-- The affine time change extends to a bijection on the real indexing set.
Its value at the pole is irrelevant to the admissible-time marginals. -/
def affineTimeEquiv (d : ℝ) : ℝ ≃ ℝ :=
  if hd : d = 0 then Equiv.refl ℝ else
    (((Equiv.mulLeft₀ (-d) (neg_ne_zero.mpr hd)).trans (Equiv.addRight (1 : ℝ))).trans
      (Equiv.inv ℝ)).trans
      ((Equiv.addRight (-1 : ℝ)).trans (Equiv.mulLeft₀ d⁻¹ (inv_ne_zero hd)))

theorem affineTimeEquiv_apply_of_factor_ne_zero (d t : ℝ) (h : affineTimeFactor d t ≠ 0) :
    affineTimeEquiv d t = affineTime d t := by
  by_cases hd : d = 0
  · subst d
    simp [affineTimeEquiv, affineTime, affineTimeFactor]
  · rw [affineTimeEquiv, dite_eq_right hd]
    change d⁻¹ * ((-d * t + 1)⁻¹ + -1) = t / (1 - d * t)
    rw [show -d * t + 1 = 1 - d * t by ring]
    have h' : 1 - d * t ≠ 0 := h
    field_simp [hd, h']
    ring

end
end InfiniteDyson
