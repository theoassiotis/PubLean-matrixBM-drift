module

public import InfiniteDyson.InterpolationContinuity
public import InfiniteDyson.FiniteInterpolationMomentBounds

/-! The full source interpolation factors in Assiotis–Li,
arXiv:2609.26386v1, Proposition 4.4, (4.3)–(4.4). The checked bare-ratio
continuity is multiplied by Definition 4.3's explicit outer correction.
No source statement or existing meaning-carrying definition is changed. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators Classical

namespace InfiniteDyson

/-- Total extension at non-atoms, matching the existing bare-ratio extension. -/
def sourceRootInterpolationAt {b : ℝ} (w : ExtendedInitial b) (x : ℝ) (z : ℂ) : ℂ :=
  if hx : 0 < w.rootMeasure {x} then sourceRootInterpolation w x hx z else 0

theorem sourceRootInterpolationAt_of_atom {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) (z : ℂ) :
    sourceRootInterpolationAt w x z = sourceRootInterpolation w x hx z := by
  simp only [sourceRootInterpolationAt, dite_eq_left hx]

theorem sourceRootInterpolationAt_eq_cutoff {b : ℝ} (w : ExtendedInitial b) (x : ℝ) (z : ℂ) :
    sourceRootInterpolationAt w x z =
      if b < |x| then Complex.exp (z / (x : ℂ) - 1) * rootInterpolationAt w x z
      else rootInterpolationAt w x z := by
  by_cases hx : 0 < w.rootMeasure {x}
  · simp only [sourceRootInterpolationAt, rootInterpolationAt, dite_eq_left hx,
      sourceRootInterpolation]
  · simp only [sourceRootInterpolationAt, rootInterpolationAt, dite_eq_right hx]
    split_ifs <;> simp

theorem continuous_rootInterpolationAt {b : ℝ} (w : ExtendedInitial b) (x : ℝ) :
    Continuous (rootInterpolationAt w x) := by
  change Continuous (fun z => rootInterpolationAt w x z)
  by_cases hx : 0 < w.rootMeasure {x}
  · simpa only [rootInterpolationAt, dite_eq_left hx, rootInterpolation] using
      (rootDeletedData w x hx).canonical_entire.continuous.div_const
        ((rootDeletedData w x hx).canonical (x : ℂ))
  · simpa only [rootInterpolationAt, dite_eq_right hx] using
      (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))

/-- The outer exponential converges locally uniformly at any nonzero matched root.
The compact-open proof uses the same checked Mathlib interface as the parameter
factor in `CanonicalContinuity`; the parameter here is the inverse root. -/
theorem tendstoLocallyUniformly_outerInterpolationExp {xN : ℕ → ℝ} {x : ℝ}
    (hxN : Tendsto xN atTop (𝓝 x)) (hx : x ≠ 0) :
    TendstoLocallyUniformly (fun n (z : ℂ) => Complex.exp (z / (xN n : ℂ) - 1))
      (fun z : ℂ => Complex.exp (z / (x : ℂ) - 1)) atTop := by
  have ha : Tendsto (fun n => (xN n : ℂ)⁻¹) atTop (𝓝 (x : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hxN).inv₀
      (Complex.ofReal_ne_zero.mpr hx)
  rw [← tendstoLocallyUniformlyOn_univ]
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (a : ℂ) : C(K, ℂ) := ⟨fun z => Complex.exp ((z : ℂ) * a - 1), by fun_prop⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f (by
    change Continuous (fun p : ℂ × K => Complex.exp ((p.2 : ℂ) * p.1 - 1))
    fun_prop)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [f, ContinuousMap.coe_mk, div_eq_mul_inv, Function.comp_def] using
    ContinuousMap.tendsto_iff_tendstoUniformly.mp (hf.continuousAt.tendsto.comp ha)

/-- The cutoff side of any matched sequence eventually agrees with the limit.
An actual limit atom cannot lie at the fixed cutoff. -/
theorem eventually_same_root_cutoff_side {b : ℝ} {xN : ℕ → ℝ} {x : ℝ}
    (hxN : Tendsto xN atTop (𝓝 x)) (hx : |x| ≠ b) :
    ∀ᶠ n in atTop, (b < |xN n| ↔ b < |x|) := by
  rcases lt_or_gt_of_ne hx with hi | ho
  · filter_upwards [hxN.abs.eventually_lt_const hi] with n hn
    exact iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge hi.le)
  · filter_upwards [hxN.abs.eventually_const_lt ho] with n hn
    exact iff_of_true hn ho

/-- The routine outer-factor adapter to bare interpolation convergence. -/
theorem sourceRootInterpolationAt_continuity_of_bare {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {xN : ℕ → ℝ} {x : ℝ}
    (hxN : Tendsto xN atTop (𝓝 x)) (hxcut : |x| ≠ b)
    (hbare : TendstoLocallyUniformly (fun n => rootInterpolationAt (u n) (xN n))
      (rootInterpolationAt v x) atTop) :
    TendstoLocallyUniformly (fun n => sourceRootInterpolationAt (u n) (xN n))
      (sourceRootInterpolationAt v x) atTop := by
  have hside := eventually_same_root_cutoff_side hxN hxcut
  by_cases ho : b < |x|
  · have hx0 : x ≠ 0 := by intro he; simp only [he, abs_zero] at ho; linarith
    have he := tendstoLocallyUniformly_outerInterpolationExp hxN hx0
    have hm := he.fun_mul₀ hbare (by fun_prop) (continuous_rootInterpolationAt v x)
    have heq : (fun z => Complex.exp (z / (x : ℂ) - 1) * rootInterpolationAt v x z) =
        sourceRootInterpolationAt v x := by
      funext z
      rw [sourceRootInterpolationAt_eq_cutoff, ite_eq_left ho]
    rw [heq] at hm
    apply hm.congr_inseparable
    filter_upwards [hside] with n hn z
    exact Inseparable.of_eq (by
      rw [sourceRootInterpolationAt_eq_cutoff, ite_eq_left (hn.mpr ho)])
  · have heq : rootInterpolationAt v x = sourceRootInterpolationAt v x := by
      funext z
      rw [sourceRootInterpolationAt_eq_cutoff, ite_eq_right ho]
    rw [heq] at hbare
    apply hbare.congr_inseparable
    filter_upwards [hside] with n hn z
    exact Inseparable.of_eq (by
      rw [sourceRootInterpolationAt_eq_cutoff, ite_eq_right (fun h => ho (hn.mp h))])

/-- Proposition 4.4, (4.4), for the full source interpolation functions and
every sequence of actual matched roots. All hypotheses are those of the
checked source-facing bare-ratio theorem. -/
theorem sourceRootInterpolation_continuity_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimple : ξ.Simple) (hsep : UniformSquareSeparation ξN)
    {xN : ℕ → ℝ} {x : ℝ} (hxN : Tendsto xN atTop (𝓝 x))
    (hAtom : ∀ᶠ n in atTop, (ξN n).HasAtom (xN n)) (hx : ξ.HasAtom x) :
    TendstoLocallyUniformly (fun n => sourceRootInterpolationAt (u n) (xN n))
      (sourceRootInterpolationAt v x) atTop := by
  have hxv : 0 < v.rootMeasure {x} := by rw [hroot]; exact hx
  exact sourceRootInterpolationAt_continuity_of_bare hb hxN
    (sourceRootInterpolation_cutoff_ne v hb x hxv)
    (rootInterpolation_continuity_of_squareSeparation hb hemb h hroot hInfinite hsimple hsep
      hxN hAtom hx)

/-- The truncation assertion in Proposition 4.4, for any fixed simple datum
and root, along every sequence of spatial cutoffs tending to infinity. -/
theorem sourceRootInterpolation_spatialTruncate_continuity {b : ℝ} (hb : 0 < b)
    (w : ExtendedInitial b) (hzero : w.gamma2 = 0) (hsimple : ∀ y, w.rootMeasure {y} ≤ 1)
    {LN : ℕ → ℝ} (hL : Tendsto LN atTop atTop) (x : ℝ) (hx : 0 < w.rootMeasure {x}) :
    TendstoLocallyUniformly (fun n => sourceRootInterpolationAt (w.spatialTruncate (LN n)) x)
      (sourceRootInterpolation w x hx) atTop := by
  have hbare := (rootInterpolation_spatialTruncate_continuity hb w hzero hsimple hL x hx).congr_right
    (fun z => (rootInterpolationAt_of_atom w x hx z).symm)
  have hs := sourceRootInterpolationAt_continuity_of_bare hb
    (u := fun n => w.spatialTruncate (LN n)) (v := w) tendsto_const_nhds
    (sourceRootInterpolation_cutoff_ne w hb x hx) hbare
  exact hs.congr_right (fun z => sourceRootInterpolationAt_of_atom w x hx z)

/-- Actual-atom version of (4.4), when the matched atoms are supplied at every index. -/
theorem sourceRootInterpolation_continuity_actual_atoms {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimple : ξ.Simple) (hsep : UniformSquareSeparation ξN)
    {xN : ℕ → ℝ} {x : ℝ} (hxN : Tendsto xN atTop (𝓝 x))
    (hAtom : ∀ n, 0 < (u n).rootMeasure {xN n}) (hx : 0 < v.rootMeasure {x}) :
    TendstoLocallyUniformly (fun n => sourceRootInterpolation (u n) (xN n) (hAtom n))
      (sourceRootInterpolation v x hx) atTop := by
  have hs := sourceRootInterpolation_continuity_of_squareSeparation hb hemb h hroot
    hInfinite hsimple hsep hxN (Eventually.of_forall (fun n => by
      change 0 < (ξN n).mass {xN n}; rw [← (hemb n).1]; exact hAtom n))
    (by change 0 < ξ.mass {x}; rw [← hroot]; exact hx)
  have hs' := hs.congr_right (fun z => sourceRootInterpolationAt_of_atom v x hx z)
  apply hs'.congr_inseparable
  exact Eventually.of_forall (fun n z => Inseparable.of_eq
    (sourceRootInterpolationAt_of_atom (u n) (xN n) (hAtom n) z))

/-- Source hypotheses discharge the zero-defect and simplicity inputs for
the expanding-truncation assertion, on either an approximant or the limit. -/
theorem sourceRootInterpolation_spatialTruncate_continuity_of_squareSeparation {b : ℝ}
    (hb : 0 < b) {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimpleN : ∀ n, (ξN n).Simple) (hsimple : ξ.Simple)
    (hsep : UniformSquareSeparation ξN) (w : ExtendedInitial b)
    (hw : w = v ∨ ∃ n, w = u n) {LN : ℕ → ℝ} (hL : Tendsto LN atTop atTop)
    (x : ℝ) (hx : 0 < w.rootMeasure {x}) :
    TendstoLocallyUniformly (fun n => sourceRootInterpolationAt (w.spatialTruncate (LN n)) x)
      (sourceRootInterpolation w x hx) atTop := by
  apply sourceRootInterpolation_spatialTruncate_continuity hb w _ _ hL x hx
  · rcases hw with rfl | ⟨n, rfl⟩
    · exact gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep
    · exact (hemb n).2.2
  · rcases hw with rfl | ⟨n, rfl⟩
    · rw [hroot]; exact hsimple
    · rw [(hemb n).1]; exact hsimpleN n

/-- Proposition 4.4, (4.3), for the full source factors over all four families:
approximants, limit, and all positive-cutoff truncations of each. -/
theorem uniform_sourceRootInterpolation_four_families_bound_of_squareSeparation {b : ℝ}
    (hb : 0 < b) {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimpleN : ∀ n, (ξN n).Simple) (hsimple : ξ.Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ExtendedInitial b, (w = v ∨ ∃ n, w = u n) → ∀ z,
      (∀ x (hx : 0 < w.rootMeasure {x}),
        ‖sourceRootInterpolation w x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2))) ∧
      ∀ L, 0 < L → ∀ x (hx : 0 < (w.spatialTruncate L).rootMeasure {x}),
        ‖sourceRootInterpolation (w.spatialTruncate L) x hx z‖ ≤
          C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
  let ε := η / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC, hbound⟩ := uniform_rootInterpolation_four_families_bound_of_squareSeparation
    hb hemb h hroot hInfinite hsimpleN hsimple hsep hε
  let A := Real.exp (ε⁻¹ * (b⁻¹ / 2) ^ 2)
  have majorize (w : ExtendedInitial b) (x : ℝ) (hx : 0 < w.rootMeasure {x}) (z : ℂ)
      (hw : ‖rootInterpolation w x hx z‖ ≤ C * Real.exp (ε * (‖z‖ ^ 2 + x ^ 2))) :
      ‖sourceRootInterpolation w x hx z‖ ≤ (A * C) * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
    calc
      _ ≤ (A * Real.exp (ε * ‖z‖ ^ 2)) * ‖rootInterpolation w x hx z‖ :=
        norm_sourceRootInterpolation_le hb hε w x hx z
      _ ≤ (A * Real.exp (ε * ‖z‖ ^ 2)) * (C * Real.exp (ε * (‖z‖ ^ 2 + x ^ 2))) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = (A * C) * Real.exp (ε * ‖z‖ ^ 2 + ε * (‖z‖ ^ 2 + x ^ 2)) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        dsimp [ε]
        nlinarith [sq_nonneg x]
  exact ⟨A * C, by positivity, fun w hw z =>
    ⟨fun x hx => majorize w x hx z ((hbound w hw z).1 x hx),
      fun L hL x hx => majorize _ x hx z ((hbound w hw z).2 L hL x hx)⟩⟩

end InfiniteDyson
