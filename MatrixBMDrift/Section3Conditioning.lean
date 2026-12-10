module

public import MatrixBMDrift.ConditionedPositivity
public import MatrixBMDrift.ConditionedRestart
public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import MatrixBMDrift.ConditionedKilledTilt
public import MatrixBMDrift.ConditionedOpenSupport

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

noncomputable def survivalQuotient {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) : ℝ :=
  determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)

private theorem tiltedKilled_mul_survivalQuotient {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (t : Time) (x y : Row n)
    (hx : ∀ i, D.eigenfunction (rate i) (x i) ≠ 0)
    (hy : ∀ i, D.eigenfunction (rate i) (y i) ≠ 0)
    (hHx : determinantH D.eigenfunction rate x ≠ 0) :
    tiltedKilledDensity D rate t x y *
      (survivalQuotient D rate y / survivalQuotient D rate x) =
        generalConditionedDensity D.eigenfunction D.p rate t x y := by
  have hX : (∏ i, D.eigenfunction (rate i) (x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hY : (∏ i, D.eigenfunction (rate i) (y i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
  rw [tiltedKilledDensity, Finset.prod_div_distrib, generalConditionedDensity]
  simp only [survivalQuotient, div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [hX, hY, hHx]

/-- Shared conditioning construction. Positivity is supplied by a callback
which receives the survival identity derived from the killed densities. -/
theorem section3_conditioning_of_killed_density_core {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate)
    (hr : ∀ i, 0 ≤ rate i)
    (K : Kernel (Row n) (EnsemblePath n)) [IsMarkovKernel K]
    (R : MarkovSemigroup (Row n)) (hMarkov : ∀ x, HasMarkovLaw (K x) observe R)
    (hstart : ∀ x, ∀ᵐ w ∂(K x), observe 0 w = x)
    (hK : ∀ x ∈ orderedIn D.interval n, K x = independentLaw (fun i => D.paths (rate i)) x)
    (hkilled : ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
      HasDensityOn (((K x).restrict (chamberSurvival D.interval t)).map (observe t))
        volume (orderedIn D.interval n) (tiltedKilledDensity D rate t x))
    (hpositive :
      (∀ y ∈ orderedIn D.interval n,
        ((independentLaw (fun i => D.paths (rate i)) y) (noCollision D.interval)).toReal =
          survivalQuotient D rate y) →
      ∀ x ∈ orderedIn D.interval n, 0 < determinantH D.eigenfunction rate x) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x ∈ orderedIn D.interval n,
        let P := independentLaw (fun i => D.paths (rate i)) x
        let A := noCollision (n := n) D.interval
        0 < determinantH D.eigenfunction rate x ∧
        P A = ENNReal.ofReal
          (determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)) ∧
        HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
        HasDensityOn (Q.kernel t x) volume (orderedIn D.interval n)
          (generalConditionedDensity D.eigenfunction D.p rate t x) := by
  let C := orderedIn D.interval n
  let s := survivalProbability K D.interval
  let H := determinantH D.eigenfunction rate
  have hC : MeasurableSet C := (isOpen_orderedIn D.isOpen_interval).measurableSet
  have hm x (hx : x ∈ C) t (ht : 0 < t) :
      HasDensityOn (((independentLaw (fun i => D.paths (rate i)) x).restrict
        (chamberSurvival D.interval t)).map (observe t)) volume C
        (tiltedKilledDensity D rate t x) := by
    rw [← hK x hx]
    exact hkilled x hx t ht
  have hreal x (hx : x ∈ C) :
      ((independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)).toReal =
        survivalQuotient D rate x :=
    noCollision_toReal_eq_eigenfunction_determinant_of_tiltedKilled
      hD hAO hstrict hr hx (hm x hx)
  have hformula x (hx : x ∈ C) : s x = ENNReal.ofReal (survivalQuotient D rate x) := by
    exact (congrArg (fun P : Measure (EnsemblePath n) => P (noCollision D.interval)) (hK x hx)).trans
      (noCollision_eq_eigenfunction_determinant_of_tiltedKilled hD hAO hstrict hr hx (hm x hx))
  have hHpos x (hx : x ∈ C) : 0 < H x := hpositive hreal x hx
  have hψ x (hx : x ∈ C) (i : Fin n) : 0 < D.eigenfunction (rate i) (x i) :=
    (hD.2 _ (hr i)).2.2.1 _ (hx.1 i)
  have hsurv x (hx : x ∈ C) : 0 < survivalQuotient D rate x :=
    div_pos (hHpos x hx) (Finset.prod_pos fun i _ => hψ x hx i)
  have h0 x (hx : x ∈ C) : s x ≠ 0 := by
    rw [hformula x hx]
    exact (ENNReal.ofReal_pos.mpr (hsurv x hx)).ne'
  obtain ⟨Q, hlaw, hkernel⟩ :=
    exists_conditionedSemigroup_of_common_markovLaw K R hMarkov hstart D.isOpen_interval
  refine ⟨Q, ?_, ?_⟩
  · intro x hx
    refine ⟨hHpos x hx, ?_, ?_⟩
    · rw [← hK x hx]
      exact hformula x hx
    · rw [← hK x hx]
      exact hlaw x (h0 x hx)
  · intro x hx t ht
    let μ := (volume : Measure (Row n)).restrict C
    let d := tiltedKilledDensity D rate t x
    let W := fun y => s y / s x
    have hd : HasDensityOn (chamberKilledKernel K D.interval t x) volume C d := by
      rw [chamberKilledKernel_apply K D.isOpen_interval]
      exact hkilled x hx t ht
    have hW : Measurable W := (measurable_survivalProbability K D.isOpen_interval).div_const _
    have hfin (y : Row n) : W y ≠ ∞ :=
      ENNReal.div_ne_top (measure_ne_top (K y) _) (h0 x hx)
    have hWquot y (hy : y ∈ C) : (W y).toReal =
        survivalQuotient D rate y / survivalQuotient D rate x := by
      change (s y / s x).toReal = _
      rw [hformula y hy, hformula x hx, ← ENNReal.ofReal_div_of_pos (hsurv x hx)]
      exact ENNReal.toReal_ofReal (div_nonneg (hsurv y hy).le (hsurv x hx).le)
    have hF : (fun y => d y * (W y).toReal) =ᵐ[μ]
        generalConditionedDensity D.eigenfunction D.p rate t x := by
      filter_upwards [ae_restrict_mem hC] with y hy
      rw [hWquot y hy]
      exact tiltedKilled_mul_survivalQuotient D rate t x y
        (fun i => (hψ x hx i).ne') (fun i => (hψ y hy i).ne') (hHpos x hx).ne'
    refine ⟨(hd.1.mul hW.ennreal_toReal.aemeasurable).congr hF, ?_, ?_⟩
    · filter_upwards [hd.2.1, hF] with y hd0 he
      exact he ▸ mul_nonneg hd0 ENNReal.toReal_nonneg
    · rw [hkernel t x (h0 x hx), hd.2.2]
      change (μ.withDensity (fun y => ENNReal.ofReal (d y))).withDensity W = _
      rw [← withDensity_mul₀ hd.1.ennreal_ofReal hW.aemeasurable]
      apply withDensity_congr_ae
      filter_upwards [hF, hd.2.1] with y he hd0
      change ENNReal.ofReal (d y) * W y = _
      rw [← ENNReal.ofReal_toReal (hfin y), ← ENNReal.ofReal_mul hd0, he]

/-- The original receiving theorem, preserving the strict killed-density
positivity route and its public statement. -/
theorem section3_conditioning_of_killed_density {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate)
    (hr : ∀ i, 0 ≤ rate i)
    (K : Kernel (Row n) (EnsemblePath n)) [IsMarkovKernel K]
    (R : MarkovSemigroup (Row n)) (hMarkov : ∀ x, HasMarkovLaw (K x) observe R)
    (hstart : ∀ x, ∀ᵐ w ∂(K x), observe 0 w = x)
    (hK : ∀ x ∈ orderedIn D.interval n, K x = independentLaw (fun i => D.paths (rate i)) x)
    (hkilled : ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
      HasDensityOn (((K x).restrict (chamberSurvival D.interval t)).map (observe t))
        volume (orderedIn D.interval n) (tiltedKilledDensity D rate t x))
    (hstrictKilled : ∀ x ∈ orderedIn D.interval n, ∃ t : Time, 0 < t ∧
      ∀ᵐ y ∂(volume.restrict (orderedIn D.interval n)),
        0 < (Matrix.of fun i j => D.p t (x i) (y j)).det) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x ∈ orderedIn D.interval n,
        let P := independentLaw (fun i => D.paths (rate i)) x
        let A := noCollision (n := n) D.interval
        0 < determinantH D.eigenfunction rate x ∧
        P A = ENNReal.ofReal
          (determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)) ∧
        HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
        HasDensityOn (Q.kernel t x) volume (orderedIn D.interval n)
          (generalConditionedDensity D.eigenfunction D.p rate t x) := by
  apply section3_conditioning_of_killed_density_core D rate hD hAO hstrict hr K R
    hMarkov hstart hK hkilled
  intro hreal x hx
  obtain ⟨t, ht, hp⟩ := hstrictKilled x hx
  exact determinantH_pos_of_noCollision_and_killedKernel hD hstrict hr hreal hx ht hp

/-- The Section 3 conditioning result using the actual independent path kernel
and the pinned Karlin–McGregor formula. The base joint Feller and strict killed
density hypotheses remain explicit. -/
theorem section3_conditioning_of_feller_and_killed_pos {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate)
    (hr : ∀ i, 0 ≤ rate i) (hFeller : D.BaseIndependentJointFeller n)
    (hstrictKilled : ∀ x ∈ orderedIn D.interval n, ∃ t : Time, 0 < t ∧
      ∀ᵐ y ∂(volume.restrict (orderedIn D.interval n)),
        0 < (Matrix.of fun i j => D.p t (x i) (y j)).det) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x ∈ orderedIn D.interval n,
        let P := independentLaw (fun i => D.paths (rate i)) x
        let A := noCollision (n := n) D.interval
        0 < determinantH D.eigenfunction rate x ∧
        P A = ENNReal.ofReal
          (determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)) ∧
        HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
        HasDensityOn (Q.kernel t x) volume (orderedIn D.interval n)
          (generalConditionedDensity D.eigenfunction D.p rate t x) := by
  obtain ⟨z, hz⟩ := hD.1.1
  let a : D.interval := ⟨z, hz⟩
  let K := independentPathKernel D hD rate hr a
  let R := independentSemigroup (fun i => D.absorbedSemigroup (rate i) (hD.2 (rate i) (hr i)))
  have hK x (hx : x ∈ orderedIn D.interval n) :
      K x = independentLaw (fun i => D.paths (rate i)) x :=
    independentPathKernel_apply_of_interior D hD rate hr a hx.1
  refine section3_conditioning_of_killed_density D rate hD hAO hstrict hr K R
    (independentPathKernel_hasMarkovLaw D hD rate hr a)
    (independentPathKernel_ae_start D hD rate hr a) hK ?_ hstrictKilled
  intro x hx t ht
  rw [hK x hx]
  exact tiltedKilledDensity_of_base_killed_density hD hr hx
    (hD.base_killed_hasDensityOn hFeller x hx ht)

/-- Section 3 conditioning from the actual pinned base Karlin--McGregor law
and explicit scalar compact-tube positivity. Joint Feller continuity and scalar
tube support are the remaining stochastic inputs. -/
theorem section3_conditioning_of_feller_and_scalar_tubes {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate)
    (hr : ∀ i, 0 ≤ rate i) (hFeller : D.BaseIndependentJointFeller n)
    (hscalarTubes : ∀ x ∈ orderedIn D.interval n, ∃ t : Time, 0 < t ∧
      ∀ i, D.ScalarCompactTubePositiveAt (x i) t) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x ∈ orderedIn D.interval n,
        let P := independentLaw (fun i => D.paths (rate i)) x
        let A := noCollision (n := n) D.interval
        0 < determinantH D.eigenfunction rate x ∧
        P A = ENNReal.ofReal
          (determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)) ∧
        HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
        HasDensityOn (Q.kernel t x) volume (orderedIn D.interval n)
          (generalConditionedDensity D.eigenfunction D.p rate t x) := by
  obtain ⟨z, hz⟩ := hD.1.1
  let a : D.interval := ⟨z, hz⟩
  let K := independentPathKernel D hD rate hr a
  let R := independentSemigroup (fun i => D.absorbedSemigroup (rate i) (hD.2 (rate i) (hr i)))
  have hK x (hx : x ∈ orderedIn D.interval n) :
      K x = independentLaw (fun i => D.paths (rate i)) x :=
    independentPathKernel_apply_of_interior D hD rate hr a hx.1
  have hkilled x (hx : x ∈ orderedIn D.interval n) t (ht : 0 < t) :
      HasDensityOn (((K x).restrict (chamberSurvival D.interval t)).map (observe t))
        volume (orderedIn D.interval n) (tiltedKilledDensity D rate t x) := by
    rw [hK x hx]
    exact tiltedKilledDensity_of_base_killed_density hD hr hx
      (hD.base_killed_hasDensityOn hFeller x hx ht)
  apply section3_conditioning_of_killed_density_core D rate hD hAO hstrict hr K R
    (independentPathKernel_hasMarkovLaw D hD rate hr a)
    (independentPathKernel_ae_start D hD rate hr a) hK hkilled
  intro hreal x hx
  obtain ⟨t, ht, htube⟩ := hscalarTubes x hx
  exact determinantH_pos_of_noCollision_and_scalar_compact_tubes
    hD hstrict hr hreal hFeller hx ht htube

end MatrixBMDrift
