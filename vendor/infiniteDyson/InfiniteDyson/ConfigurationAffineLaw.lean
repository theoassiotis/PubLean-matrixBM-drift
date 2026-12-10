module

public import InfiniteDyson.ConfigurationStandardBorel
public import InfiniteDyson.AffineKernel
public import InfiniteDyson.TheoremA
public import InfiniteDyson.SpaceTimeJacobian
public import Mathlib.Topology.Instances.Matrix






@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace InfiniteDyson

noncomputable section

/-- A spatial homeomorphism transports configurations without changing multiplicities. -/
def Configuration.mapHomeomorph (h : ℝ ≃ₜ ℝ) (ξ : Configuration) : Configuration where
  mass := ξ.mass.map h
  locallyFinite := by
    let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    let : IsFiniteMeasureOnCompacts (ξ.mass.map h) := ⟨fun K hK => by
      rw [Measure.map_apply h.continuous.measurable hK.measurableSet]
      exact (h.isCompact_preimage.mpr hK).measure_lt_top⟩
    infer_instance
  integerOnCompacts := by
    intro A hA hAc
    rw [Measure.map_apply h.continuous.measurable hA]
    apply ξ.integerOnCompacts (h ⁻¹' A) (h.continuous.measurable hA)
    rw [← h.preimage_closure]
    exact h.isCompact_preimage.mpr hAc

@[simp] theorem Configuration.mapHomeomorph_mass (h : ℝ ≃ₜ ℝ) (ξ : Configuration) :
    (ξ.mapHomeomorph h).mass = ξ.mass.map h := rfl

theorem measurable_configuration_mapHomeomorph (h : ℝ ≃ₜ ℝ) :
    Measurable (Configuration.mapHomeomorph h) := by
  apply measurable_configuration_iff_mass.mpr
  exact (Measure.measurable_map h h.continuous.measurable).comp measurable_configuration_mass

/-- The positive affine homeomorphism `x ↦ a*x+c`. -/
def positiveAffineHomeomorph (a c : ℝ) (ha : 0 < a) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addRight c)

@[simp] theorem positiveAffineHomeomorph_apply (a c : ℝ) (ha : 0 < a) (x : ℝ) :
    positiveAffineHomeomorph a c ha x = a * x + c := rfl

 
def Configuration.affinePush (a c : ℝ) (ha : 0 < a) (ξ : Configuration) : Configuration :=
  ξ.mapHomeomorph (positiveAffineHomeomorph a c ha)

@[simp] theorem Configuration.affinePush_mass (a c : ℝ) (ha : 0 < a) (ξ : Configuration) :
    (ξ.affinePush a c ha).mass = ξ.mass.map (fun x => a * x + c) := rfl

theorem measurable_configuration_affinePush (a c : ℝ) (ha : 0 < a) :
    Measurable (Configuration.affinePush a c ha) :=
  measurable_configuration_mapHomeomorph (positiveAffineHomeomorph a c ha)

/-- Per-time affine transport of coordinate paths. Outside positive-scale times
we use the untransformed configuration, making this a total configuration map. -/
def configurationAffinePathMap (θ a c : ℝ → ℝ)
    (x : ℝ → Configuration) (t : ℝ) : Configuration :=
  if ha : 0 < a t then (x (θ t)).affinePush (a t) (c t) ha else x (θ t)

theorem measurable_configurationAffinePathMap (θ a c : ℝ → ℝ) :
    Measurable (configurationAffinePathMap θ a c) := by
  apply Measurable.of_eval
  intro t
  unfold configurationAffinePathMap
  split_ifs with ha
  · exact (measurable_configuration_affinePush (a t) (c t) ha).comp (measurable_pi_apply (θ t))
  · exact measurable_pi_apply (θ t)

/-- Exact per-time mass pushforward for the path map on positive-scale times. -/
theorem configurationAffinePathMap_mass (θ a c : ℝ → ℝ)
    (x : ℝ → Configuration) {t : ℝ} (ht : 0 < a t) :
    (configurationAffinePathMap θ a c x t).mass =
      (x (θ t)).mass.map (fun y => a t * y + c t) := by
  simp only [configurationAffinePathMap, dite_eq_left ht, Configuration.affinePush_mass]

/-- The nonvanishing gauge factor multiplies columns by `g` and rows by `g⁻¹`. -/
def gaugeKernel (K : CorrelationKernel) (g : ℝ → ℝ → ℂ) : CorrelationKernel :=
  fun s x t y => (g t y / g s x) * K s x t y

/-- A nonzero gauge cancels exactly from every finite correlation determinant. -/
theorem correlationDet_gaugeKernel (K : CorrelationKernel) (g : ℝ → ℝ → ℂ)
    (J : Finset ℝ) (n : ℕ) (u : Fin n → J × ℝ)
    (hg : ∀ i, g (u i).1 (u i).2 ≠ 0) :
    correlationDet (InfiniteDyson.gaugeKernel K g) J n u = correlationDet K J n u := by
  classical
  let v : Fin n → ℂ := fun i => g (u i).1 (u i).2
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => K (u i).1 (u i).2 (u j).1 (u j).2
  change (Matrix.of fun i j => (v j / v i) * A i j).det = A.det
  calc
    _ = (Matrix.of fun i j => v j * ((v i)⁻¹ * A i j)).det := by
      congr 1
      ext i j
      simp only [Matrix.of_apply, div_eq_mul_inv]
      ring
    _ = (∏ i, v i) * (Matrix.of fun i j => (v i)⁻¹ * A i j).det :=
      Matrix.det_mul_row v _
    _ = (∏ i, v i) * ((∏ i, (v i)⁻¹) * A.det) := by rw [Matrix.det_mul_column]
    _ = A.det := by
      rw [Finset.prod_inv_distrib, ← mul_assoc, mul_inv_cancel₀, one_mul]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hg i




theorem Determinantal.gaugeKernel {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) (g : ℝ → ℝ → ℂ)
    (hg : ∀ s ∈ S, Continuous (g s)) (hg0 : ∀ s ∈ S, ∀ x, g s x ≠ 0) :
    Determinantal S P (InfiniteDyson.gaugeKernel K g) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro s hs t ht
    have hratio : Continuous (fun p : ℝ × ℝ => g t p.2 / g s p.1) :=
      ((hg t ht).comp continuous_snd).div ((hg s hs).comp continuous_fst)
        (fun p => hg0 s hs p.1)
    obtain ⟨hKmeas, hKbound⟩ := h.2.1 s hs t ht
    refine ⟨hratio.measurable.mul hKmeas, ?_⟩
    intro C hC
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hratio.continuousOn
    obtain ⟨N, hN⟩ := hKbound C hC
    refine ⟨max M 0 * max N 0, fun p hp => ?_⟩
    change ‖(g t p.2 / g s p.1) * K s p.1 t p.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((hM p hp).trans (le_max_left _ _))
      ((hN p hp).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  · intro J hJ n
    have hdet (u : Fin n → J × ℝ) :
        correlationDet (InfiniteDyson.gaugeKernel K g) J n u = correlationDet K J n u :=
      correlationDet_gaugeKernel K g J n u (fun i => hg0 (u i).1 (hJ (u i).1.property) (u i).2)
    simp_rw [hdet]
    exact h.2.2 J hJ n

/-- The Gaussian gauge in Proposition 3.10 is continuous and nonvanishing
on each admissible time, so it meets the gauge-invariance provisos. -/
theorem affineGauge_continuous (r d t : ℝ) : Continuous (InfiniteDyson.affineGauge r d t) := by
  unfold affineGauge affineGaugeExponent
  fun_prop

theorem affineGauge_ne_zero (r d t x : ℝ) : affineGauge r d t x ≠ 0 :=
  Complex.exp_ne_zero _

/-- Remark 3.9 applies to the exact Gaussian gauge in Proposition 3.10. -/
theorem Determinantal.affineGauge {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) (r d : ℝ) :
    Determinantal S P (InfiniteDyson.gaugeKernel K (InfiniteDyson.affineGauge r d)) :=
  h.gaugeKernel (InfiniteDyson.affineGauge r d) (fun _ _ => affineGauge_continuous r d _)
    (fun _ _ _ => affineGauge_ne_zero r d _ _)

/-- A bijection of space-time coordinates preserving singleton masses lifts to
a bijection of labelled atoms, including configurations with multiplicities. -/
def spaceTimeAtomsEquiv {J J' : Finset ℝ} {x y : ℝ → Configuration}
    (e : (J × ℝ) ≃ (J' × ℝ))
    (hm : ∀ a : J × ℝ, (y a.1).mass {a.2} = (x (e a).1).mass {(e a).2}) :
    SpaceTimeAtoms J y ≃ SpaceTimeAtoms J' x :=
  (e.prodCongr (Equiv.refl ℕ)).subtypeEquiv (fun a => by
    change (a.2 : ℝ≥0∞) < (y a.1.1).mass {a.1.2} ↔
      (a.2 : ℝ≥0∞) < (x (e a.1).1).mass {(e a.1).2}
    rw [hm a.1])

@[simp] theorem spaceTimeAtomsEquiv_coord {J J' : Finset ℝ} {x y : ℝ → Configuration}
    (e : (J × ℝ) ≃ (J' × ℝ))
    (hm : ∀ a : J × ℝ, (y a.1).mass {a.2} = (x (e a).1).mass {(e a).2})
    (a : SpaceTimeAtoms J y) :
    (spaceTimeAtomsEquiv e hm a).val.1 = e a.val.1 := rfl

/-- Factorial counts transport by a bijection of labelled atoms; repeated atoms
and arbitrary multiplicities are retained by the embedding-based definition. -/
theorem factorialCount_transport {J J' : Finset ℝ} {x y : ℝ → Configuration}
    (e : (J × ℝ) ≃ (J' × ℝ))
    (hm : ∀ a : J × ℝ, (y a.1).mass {a.2} = (x (e a).1).mass {(e a).2})
    (n : ℕ) (A : Set (Fin n → J × ℝ)) :
    factorialCount J y n A = factorialCount J' x n
      ((fun u : Fin n → J' × ℝ => fun i => e.symm (u i)) ⁻¹' A) := by
  classical
  let E := (Equiv.refl (Fin n)).embeddingCongr (spaceTimeAtomsEquiv e hm)
  let f : (Fin n ↪ SpaceTimeAtoms J' x) → ℝ≥0∞ := fun a =>
    if (fun i => e.symm (a i).val.1) ∈ A then 1 else 0
  have heq : ∀ a : Fin n ↪ SpaceTimeAtoms J y,
      f (E a) = if (fun i => (a i).val.1) ∈ A then 1 else 0 := by
    intro a
    unfold f E
    simp only [Equiv.embeddingCongr_apply, Function.Embedding.congr, Function.Embedding.trans_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.toEmbedding_apply,
      spaceTimeAtomsEquiv_coord, Equiv.symm_apply_apply]
  unfold factorialCount
  change (∑' a : Fin n ↪ SpaceTimeAtoms J y,
      if (fun i => (a i).val.1) ∈ A then (1 : ℝ≥0∞) else 0) = ∑' a, f a
  simp_rw [← heq]
  exact E.tsum_eq f

/-- Singleton counts transform exactly under a spatial homeomorphism. -/
theorem Configuration.mapHomeomorph_mass_singleton (h : ℝ ≃ₜ ℝ) (ξ : Configuration) (y : ℝ) :
    (ξ.mapHomeomorph h).mass {y} = ξ.mass {h.symm y} := by
  rw [Configuration.mapHomeomorph_mass, Measure.map_apply h.continuous.measurable (measurableSet_singleton y)]
  congr 1
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  exact ⟨fun hx => h.injective (by simpa using hx), fun hx => by simp [hx]⟩



theorem measurable_correlationDet {S : Set ℝ} {K : CorrelationKernel}
    (hK : ∀ s ∈ S, ∀ t ∈ S, Measurable (fun p : ℝ × ℝ => K s p.1 t p.2))
    {J : Finset ℝ} (hJ : ↑J ⊆ S) (n : ℕ) : Measurable (correlationDet K J n) := by
  classical
  have hm : Measurable (fun p : (J × J) × (ℝ × ℝ) => K p.1.1 p.2.1 p.1.2 p.2.2) :=
    measurable_from_prod_countable_right fun st => hK st.1 (hJ st.1.property) st.2 (hJ st.2.property)
  unfold correlationDet
  apply (continuous_id.matrix_det : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.det)).measurable.comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact hm.comp (show Measurable (fun u : Fin n → J × ℝ =>
    (((u i).1, (u j).1), ((u i).2, (u j).2))) by fun_prop)

/-- The spatial inverse of a positive affine map. -/
theorem positiveAffineHomeomorph_symm_apply (a c : ℝ) (ha : 0 < a) (y : ℝ) :
    (positiveAffineHomeomorph a c ha).symm y = (y - c) / a := by
  apply (positiveAffineHomeomorph a c ha).injective
  simp only [Homeomorph.apply_symm_apply, positiveAffineHomeomorph_apply]
  field_simp
  ring

/-- Singleton masses after positive affine pushforward. -/
theorem Configuration.affinePush_mass_singleton (a c : ℝ) (ha : 0 < a)
    (ξ : Configuration) (y : ℝ) :
    (ξ.affinePush a c ha).mass {y} = ξ.mass {(y - c) / a} := by
  change (ξ.mapHomeomorph (positiveAffineHomeomorph a c ha)).mass {y} = _
  rw [Configuration.mapHomeomorph_mass_singleton, positiveAffineHomeomorph_symm_apply]

/-- Column-normalized affine transport of a space-time correlation kernel.
The normalization is the spatial Lebesgue Jacobian at the column coordinate. -/
def affineTransportKernel (θ a c : ℝ → ℝ) (K : CorrelationKernel) : CorrelationKernel :=
  fun s x t y => (a t : ℂ)⁻¹ * K (θ s) ((x - c s) / a s) (θ t) ((y - c t) / a t)

/-- The affine spatial Jacobian multiplies the correlation determinant once per point. -/
theorem correlationDet_affineTransportKernel
    (θ a c : ℝ → ℝ) (K : CorrelationKernel)
    {J J' : Finset ℝ} (τ : J ≃ J') (hτ : ∀ t : J, ((τ t : J') : ℝ) = θ t)
    (n : ℕ) (u : Fin n → J × ℝ) :
    correlationDet (affineTransportKernel θ a c K) J n u =
      (∏ i : Fin n, (a (u i).1 : ℂ)⁻¹) *
        correlationDet K J' n
          (fun i => (τ (u i).1, ((u i).2 - c (u i).1) / a (u i).1)) := by
  classical
  unfold correlationDet affineTransportKernel
  simp only [hτ]
  exact Matrix.det_mul_row _ _

/-- Fixed-time measurability and local bounds are preserved by positive affine transport. -/
theorem affineTransportKernel_regular {S S' : Set ℝ} {K : CorrelationKernel}
    (hK : ∀ s ∈ S', ∀ t ∈ S', Measurable (fun p : ℝ × ℝ => K s p.1 t p.2) ∧
      ∀ C : Set (ℝ × ℝ), IsCompact C → ∃ M : ℝ, ∀ p ∈ C, ‖K s p.1 t p.2‖ ≤ M)
    (θ a c : ℝ → ℝ) (hθ : MapsTo θ S S') :
    ∀ s ∈ S, ∀ t ∈ S, Measurable (fun p : ℝ × ℝ => affineTransportKernel θ a c K s p.1 t p.2) ∧
      ∀ C : Set (ℝ × ℝ), IsCompact C →
        ∃ M : ℝ, ∀ p ∈ C, ‖affineTransportKernel θ a c K s p.1 t p.2‖ ≤ M := by
  intro s hs t ht
  let F : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 - c s) / a s, (p.2 - c t) / a t)
  have hF : Continuous F := by dsimp only [F]; fun_prop
  obtain ⟨hm, hb⟩ := hK (θ s) (hθ hs) (θ t) (hθ ht)
  refine ⟨((hm.comp hF.measurable).const_mul ((a t : ℂ)⁻¹)), ?_⟩
  intro C hC
  obtain ⟨M, hM⟩ := hb (F '' C) (hC.image hF)
  refine ⟨‖(a t : ℂ)⁻¹‖ * M, fun p hp => ?_⟩
  change ‖(a t : ℂ)⁻¹ * K (θ s) (F p).1 (θ t) (F p).2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM (F p) (mem_image_of_mem F hp)) (norm_nonneg _)

/-- A finite set of times is equivalent to its image under an injective time change. -/
def timeImageEquiv (θ : ℝ → ℝ) (J : Finset ℝ) (hθ : InjOn θ (↑J : Set ℝ)) : J ≃ J.image θ := by
  classical
  let f : J → J.image θ := fun t => ⟨θ t, Finset.mem_image.mpr ⟨t, t.property, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t hst
    apply Subtype.ext
    exact hθ s.property t.property (congrArg Subtype.val hst)
  · intro t
    obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp t.property
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

@[simp] theorem timeImageEquiv_apply (θ : ℝ → ℝ) (J : Finset ℝ)
    (hθ : InjOn θ (↑J : Set ℝ)) (t : J) :
    ((timeImageEquiv θ J hθ t : J.image θ) : ℝ) = θ t := rfl

/-- The path-level affine map preserves every labelled atom multiplicity. -/
theorem configurationAffinePathMap_mass_singleton (θ a c : ℝ → ℝ)
    (x : ℝ → Configuration) {t : ℝ} (ht : 0 < a t) (y : ℝ) :
    (configurationAffinePathMap θ a c x t).mass {y} =
      (x (θ t)).mass {(y - c t) / a t} := by
  simp only [configurationAffinePathMap, dite_eq_left ht]
  exact Configuration.affinePush_mass_singleton (a t) (c t) ht (x (θ t)) y

/-- A spatial homeomorphism induces a measurable equivalence on configurations. -/
def configurationHomeomorphEquiv (h : ℝ ≃ₜ ℝ) : Configuration ≃ᵐ Configuration where
  toFun := Configuration.mapHomeomorph h
  invFun := Configuration.mapHomeomorph h.symm
  left_inv ξ := by
    apply Configuration.ext_mass
    simp only [Configuration.mapHomeomorph_mass]
    rw [Measure.map_map h.symm.continuous.measurable h.continuous.measurable]
    have he : (h.symm : ℝ → ℝ) ∘ h = id := funext h.symm_apply_apply
    rw [he, Measure.map_id]
  right_inv ξ := by
    apply Configuration.ext_mass
    simp only [Configuration.mapHomeomorph_mass]
    rw [Measure.map_map h.continuous.measurable h.symm.continuous.measurable]
    have he : (h : ℝ → ℝ) ∘ h.symm = id := funext h.apply_symm_apply
    rw [he, Measure.map_id]
  measurable_toFun := measurable_configuration_mapHomeomorph h
  measurable_invFun := measurable_configuration_mapHomeomorph h.symm

/-- Coordinatewise spatial transport after a permutation of the time coordinates.
No time regularity is needed for the product sigma-field on coordinate paths. -/
def configurationPathEquiv (θ : ℝ ≃ ℝ) (φ : ℝ → ℝ ≃ₜ ℝ) :
    (ℝ → Configuration) ≃ᵐ (ℝ → Configuration) where
  toFun x t := configurationHomeomorphEquiv (φ t) (x (θ t))
  invFun y t := (configurationHomeomorphEquiv (φ (θ.symm t))).symm (y (θ.symm t))
  left_inv x := by
    funext t
    simp only [Equiv.apply_symm_apply, MeasurableEquiv.symm_apply_apply]
  right_inv y := by
    funext t
    simp only [Equiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply]
  measurable_toFun := Measurable.of_eval fun t =>
    (configurationHomeomorphEquiv (φ t)).measurable.comp (measurable_pi_apply (θ t))
  measurable_invFun := Measurable.of_eval fun t =>
    (configurationHomeomorphEquiv (φ (θ.symm t))).symm.measurable.comp (measurable_pi_apply (θ.symm t))

/-- Extend positive affine maps to harmless identity maps at all other times. -/
def totalPositiveAffineHomeomorph (a c : ℝ) : ℝ ≃ₜ ℝ :=
  if ha : 0 < a then positiveAffineHomeomorph a c ha else Homeomorph.refl ℝ

/-- A total measurable path equivalence realizing all prescribed positive affine slices. -/
def configurationAffinePathEquiv (θ : ℝ ≃ ℝ) (a c : ℝ → ℝ) :
    (ℝ → Configuration) ≃ᵐ (ℝ → Configuration) :=
  configurationPathEquiv θ (fun t => totalPositiveAffineHomeomorph (a t) (c t))

theorem configurationAffinePathEquiv_mass (θ : ℝ ≃ ℝ) (a c : ℝ → ℝ)
    (x : ℝ → Configuration) {t : ℝ} (ht : 0 < a t) :
    (configurationAffinePathEquiv θ a c x t).mass =
      (x (θ t)).mass.map (fun y => a t * y + c t) := by
  change ((x (θ t)).mapHomeomorph (totalPositiveAffineHomeomorph (a t) (c t))).mass = _
  simp only [totalPositiveAffineHomeomorph, dite_eq_left ht, Configuration.mapHomeomorph_mass]
  rfl

theorem configurationAffinePathEquiv_mass_singleton (θ : ℝ ≃ ℝ) (a c : ℝ → ℝ)
    (x : ℝ → Configuration) {t : ℝ} (ht : 0 < a t) (y : ℝ) :
    (configurationAffinePathEquiv θ a c x t).mass {y} =
      (x (θ t)).mass {(y - c t) / a t} := by
  change ((x (θ t)).mapHomeomorph (totalPositiveAffineHomeomorph (a t) (c t))).mass {y} = _
  simp only [totalPositiveAffineHomeomorph, dite_eq_left ht]
  exact Configuration.affinePush_mass_singleton (a t) (c t) ht (x (θ t)) y

 
theorem Determinantal.congrKernel {S : Set ℝ} {P : ConfigurationLaw} {K K' : CorrelationKernel}
    (h : Determinantal S P K)
    (hK : ∀ s ∈ S, ∀ t ∈ S, ∀ x y : ℝ, K' s x t y = K s x t y) :
    Determinantal S P K' := by
  refine ⟨h.1, ?_, ?_⟩
  · intro s hs t ht
    simpa only [hK s hs t ht] using h.2.1 s hs t ht
  · intro J hJ n
    have he (u : Fin n → J × ℝ) : correlationDet K' J n u = correlationDet K J n u := by
      unfold correlationDet
      congr 1
      ext i j
      exact hK (u i).1 (hJ (u i).1.property) (u j).1 (hJ (u j).1.property) (u i).2 (u j).2
    simp_rw [he]
    exact h.2.2 J hJ n

/-- Transport of the full determinantal-law predicate by a time permutation and
positive affine spatial slices. Multiplicities, factorial measurability, and all
mixed-time Lebesgue Jacobians are included. -/
theorem Determinantal.affinePathEquiv {S S' : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S' P K) (θ : ℝ ≃ ℝ) (a c : ℝ → ℝ)
    (hθ : MapsTo θ S S') (ha : ∀ t ∈ S, 0 < a t) :
    Determinantal S (P.map (configurationAffinePathEquiv θ a c))
      (affineTransportKernel θ a c K) := by
  classical
  let F := configurationAffinePathEquiv θ a c
  have : IsProbabilityMeasure P := h.1
  refine ⟨inferInstance, affineTransportKernel_regular h.2.1 θ a c hθ, ?_⟩
  intro J hJ n
  let J' := J.image θ
  let τ : J ≃ J' := timeImageEquiv θ J θ.injective.injOn
  let aJ : J → ℝ := fun t => a t
  let cJ : J → ℝ := fun t => c t
  have haJ : ∀ t : J, 0 < aJ t := fun t => ha t (hJ t.property)
  let E := spaceTimeAffineEquiv τ aJ cJ haJ
  let H := spaceTimeAffineTupleEquiv τ aJ cJ haJ n
  have hτ (t : J) : ((τ t : J') : ℝ) = θ t := timeImageEquiv_apply θ J _ t
  have hJ' : ↑J' ⊆ S' := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact hθ (hJ hs)
  obtain ⟨hpos, hfact⟩ := h.2.2 J' hJ' n
  let r : (Fin n → J × ℝ) → ℝ := fun u => ∏ i, (a (u i).1)⁻¹
  let w : (Fin n → J × ℝ) → ℝ≥0∞ := fun u => ∏ i, ENNReal.ofReal (a (u i).1)⁻¹
  have hr (u : Fin n → J × ℝ) : 0 ≤ r u :=
    Finset.prod_nonneg fun i _ => (inv_pos.mpr (haJ (u i).1)).le
  have hw : Measurable w := by
    apply Finset.measurable_fun_prod
    intro i _
    exact (measurable_of_countable (fun t : J => ENNReal.ofReal (a t)⁻¹)).comp
      (measurable_fst.comp (measurable_pi_apply i))
  have hw0 (u : Fin n → J × ℝ) : w u ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (haJ (u i).1)))
  have hwr (u : Fin n → J × ℝ) : w u = ENNReal.ofReal (r u) :=
    (ENNReal.ofReal_prod_of_nonneg (fun i _ => (inv_pos.mpr (haJ (u i).1)).le)).symm
  have hmap : (spaceTimeReference J' n).map H = (spaceTimeReference J n).withDensity w :=
    map_spaceTimeReference_affine τ aJ cJ haJ n
  have hac : spaceTimeReference J n ≪ (spaceTimeReference J' n).map H := by
    rw [hmap]
    exact withDensity_absolutelyContinuous' hw.aemeasurable (Eventually.of_forall hw0)
  have hd (u : Fin n → J × ℝ) :
      correlationDet (affineTransportKernel θ a c K) J n u =
        (r u : ℂ) * correlationDet K J' n (H.symm u) := by
    rw [correlationDet_affineTransportKernel θ a c K τ hτ n u]
    congr 1
    exact (Complex.ofReal_prod Finset.univ (fun i => (a (u i).1)⁻¹)).trans
      (by simp only [Complex.ofReal_inv]) |>.symm
  have hbasepos : ∀ᵐ u ∂spaceTimeReference J n,
      (correlationDet K J' n (H.symm u)).im = 0 ∧ 0 ≤ (correlationDet K J' n (H.symm u)).re := by
    apply hac.ae_le
    apply H.measurableEmbedding.ae_map_iff.mpr
    simpa only [MeasurableEquiv.symm_apply_apply] using hpos
  have hrho (u : Fin n → J × ℝ) :
      ENNReal.ofReal (correlationDet (affineTransportKernel θ a c K) J n u).re =
        w u * ENNReal.ofReal (correlationDet K J' n (H.symm u)).re := by
    rw [hd]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [ENNReal.ofReal_mul (hr u), hwr]
  refine ⟨?_, ?_⟩
  · filter_upwards [hbasepos] with u hu
    rw [hd]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero, hu.1, mul_zero]
    exact ⟨trivial, mul_nonneg (hr u) hu.2⟩
  · intro A hA
    let B := H ⁻¹' A
    have hB : MeasurableSet B := H.measurable hA
    have hcount (x : ℝ → Configuration) :
        factorialCount J (F x) n A = factorialCount J' x n B := by
      have hm (p : J × ℝ) :
          (F x p.1).mass {p.2} = (x (E.symm p).1).mass {(E.symm p).2} := by
        rw [configurationAffinePathEquiv_mass_singleton θ a c x (haJ p.1)]
        simp only [E, spaceTimeAffineEquiv_symm_apply, aJ, cJ, hτ]
      exact factorialCount_transport E.symm.toEquiv hm n A
    obtain ⟨hm, hi⟩ := hfact B hB
    have hfm : AEMeasurable (fun x => factorialCount J x n A) (P.map F) := by
      apply F.measurableEmbedding.aemeasurable_map_iff.mpr
      change AEMeasurable (fun x => factorialCount J (F x) n A) P
      simpa only [hcount] using hm
    refine ⟨hfm, ?_⟩
    rw [F.measurableEmbedding.lintegral_map]
    simp_rw [hcount]
    rw [hi]
    have hdmeas : Measurable (fun u : Fin n → J × ℝ =>
        ENNReal.ofReal (correlationDet K J' n (H.symm u)).re) :=
      (Complex.continuous_re.measurable.comp
        ((measurable_correlationDet (fun s hs t ht => (h.2.1 s hs t ht).1) hJ' n).comp
          H.symm.measurable)).ennreal_ofReal
    calc
      _ = ∫⁻ u in A, ENNReal.ofReal (correlationDet K J' n (H.symm u)).re
          ∂(spaceTimeReference J' n).map H := by
        rw [H.measurableEmbedding.restrict_map, H.measurableEmbedding.lintegral_map]
        simp only [MeasurableEquiv.symm_apply_apply]
        rfl
      _ = ∫⁻ u in A, w u * ENNReal.ofReal (correlationDet K J' n (H.symm u)).re
          ∂spaceTimeReference J n := by
        rw [hmap]
        exact setLIntegral_withDensity_eq_setLIntegral_mul _ hw hdmeas hA
      _ = _ := by simp_rw [← hrho]

/-- Combining the source Gaussian gauge with the symmetric square-root
normalization converts the Jacobian-normalized transport kernel to (3.12). -/
def affineLawGauge (r d t x : ℝ) : ℂ :=
  affineGauge r d t x * (Real.sqrt (affineTimeFactor d t) : ℂ)

theorem affineKernelFactor_eq_lawGauge (r d s x t y : ℝ)
    (hAs : 0 < affineTimeFactor d s) (hAt : 0 < affineTimeFactor d t) :
    affineKernelFactor r d s x t y =
      (affineLawGauge r d t y / affineLawGauge r d s x) * (affineTimeFactor d t : ℂ)⁻¹ := by
  have hs : (Real.sqrt (affineTimeFactor d s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hAs).ne'
  have ht : (Real.sqrt (affineTimeFactor d t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hAt).ne'
  have hsq : (Real.sqrt (affineTimeFactor d t) : ℂ) ^ 2 = (affineTimeFactor d t : ℂ) := by
    exact_mod_cast Real.sq_sqrt hAt.le
  have hAc : (affineTimeFactor d t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAt.ne'
  unfold affineKernelFactor affineLawGauge
  field_simp [hs, ht, hAc, affineGauge_ne_zero r d s x]
  rw [← hsq]



theorem theoremAAffine_of_construction (Xi : DysonFamily) (h : TheoremAConstruction Xi) :
    TheoremAAffine Xi := by
  intro b hb v
  let v₀ := v.withScalars 0 0 (le_refl 0)
  let θ := affineTimeEquiv v.gamma2
  let a := affineTimeFactor v.gamma2
  let c : ℝ → ℝ := fun t => -(v.gamma1 * t)
  let F := configurationAffinePathEquiv θ a c
  have hpos (t : ℝ) (ht : t ∈ v.times) : 0 < a t := affineTimeFactor_pos ht
  have htime (t : ℝ) (ht : t ∈ v.times) : θ t = affineTime v.gamma2 t :=
    affineTimeEquiv_apply_of_factor_ne_zero v.gamma2 t (hpos t ht).ne'
  have hθ : MapsTo θ v.times v₀.times := by
    intro t ht
    change 0 < θ t ∧ v₀.gamma2 * θ t < 1
    rw [htime t ht]
    constructor
    · exact div_pos ht.1 (hpos t ht)
    · simp only [v₀, ExtendedInitial.gamma2_withScalars, zero_mul]
      norm_num
  have hbase : Determinantal v₀.times (Xi b v₀) (extendedKernel v₀) := (h b hb v₀).1
  have htrans := hbase.affinePathEquiv θ a c hθ hpos
  let g := affineLawGauge v.gamma1 v.gamma2
  have hg (t : ℝ) (_ht : t ∈ v.times) : Continuous (g t) := by
    unfold g affineLawGauge
    exact (affineGauge_continuous _ _ _).mul continuous_const
  have hg0 (t : ℝ) (ht : t ∈ v.times) (x : ℝ) : g t x ≠ 0 := by
    apply mul_ne_zero (affineGauge_ne_zero _ _ _ _)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos t ht)).ne'
  have hgauge := htrans.gaugeKernel g hg hg0
  have hdet : Determinantal v.times ((Xi b v₀).map F) (extendedKernel v) := by
    apply hgauge.congrKernel
    intro s hs t ht x y
    rw [extendedKernel_affine v hs ht,
      affineKernelFactor_eq_lawGauge _ _ _ _ _ _ (hpos s hs) (hpos t ht)]
    unfold gaugeKernel affineTransportKernel
    rw [htime s hs, htime t ht]
    simp only [c, sub_neg_eq_add, a, affineSpace, g, v₀, mul_assoc]
  refine ⟨F, F.measurable, Eventually.of_forall (fun x t ht => ?_), (h b hb v).2.1 _ hdet⟩
  have hm := configurationAffinePathEquiv_mass θ a c x (hpos t ht)
  rw [htime t ht] at hm
  simpa only [F, a, c, affineTime, affineTimeFactor, sub_eq_add_neg] using hm

end
end InfiniteDyson
