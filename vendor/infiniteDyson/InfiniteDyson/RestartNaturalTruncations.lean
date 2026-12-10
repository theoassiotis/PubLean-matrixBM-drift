module

public import InfiniteDyson.InfiniteLinearStatisticMoments
public import InfiniteDyson.ClosedDysonSpatialTruncation

/-! Natural reciprocal parameters of the finite truncations in Lemma 6.2. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology TopologicalSpace
open scoped BigOperators Classical ENNReal Topology

namespace InfiniteDyson

theorem reciprocalPartial_of_closedTruncation {ξ ζ : Configuration} {b : ℝ} {L R : ℕ}
    (hζ : ζ.mass = ξ.mass.restrict (Icc (-(L : ℝ)) (L : ℝ))) (hR : L ≤ R) :
    reciprocalPartial ζ b R = reciprocalPartial ξ b L := by
  have hm : MeasurableSet {x : ℝ | b < |x| ∧ |x| ≤ (R : ℝ)} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have he : {x : ℝ | b < |x| ∧ |x| ≤ (R : ℝ)} ∩ Icc (-(L : ℝ)) (L : ℝ) =
      {x : ℝ | b < |x| ∧ |x| ≤ (L : ℝ)} := by
    ext x
    change (b < |x| ∧ |x| ≤ (R : ℝ)) ∧ x ∈ Icc (-(L : ℝ)) (L : ℝ) ↔
      b < |x| ∧ |x| ≤ (L : ℝ)
    exact ⟨fun hx => ⟨hx.1.1, abs_le.mpr hx.2⟩, fun hx =>
      ⟨⟨hx.1, hx.2.trans (by exact_mod_cast hR)⟩, abs_le.mp hx.2⟩⟩
  unfold reciprocalPartial
  rw [hζ, Measure.restrict_restrict hm, he]

theorem ExtendedInitial.naturalData_of_closedTruncation_roots {ξ : Configuration} {b : ℝ}
    (u : ExtendedInitial b) (hb : 0 < b) (L : ℕ)
    (hμ : u.rootMeasure = ξ.mass.restrict (Icc (-(L : ℝ)) (L : ℝ))) :
    NaturalData (ξ.restrict (Icc (-(L : ℝ)) (L : ℝ)) measurableSet_Icc)
      (u.withScalars (reciprocalPartial ξ b L) 0 (le_refl 0)) := by
  let ξL := ξ.restrict (Icc (-(L : ℝ)) (L : ℝ)) measurableSet_Icc
  let p := reciprocalPartial ξ b L
  have hξL : u.rootConfiguration = ξL := Configuration.ext_mass hμ
  have ha : NaturalData u.rootConfiguration (u.withScalars p 0 (le_refl 0)) := by
    refine ⟨u.rootConfiguration_cutoff hb, u.squareTail_rootConfiguration_lt_top hb,
      ⟨rfl, rfl, u.gamma2_withScalars p 0 _⟩, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop L] with R hR
    exact (reciprocalPartial_of_closedTruncation hμ hR).symm
  change NaturalData ξL (u.withScalars p 0 (le_refl 0))
  rw [← hξL]
  exact ha

/-- The natural finite correction changes exactly the linear parameter.
If the cutoff sequence describes the actual closed restrictions, the
corrected parameters are natural for them and converge in all coordinates. -/
theorem NaturalData.closedTruncations_natural_and_converge {ξ : Configuration} {b : ℝ}
    {v : ExtendedInitial b} (h : NaturalData ξ v)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hMass : ∀ n, (v.spatialTruncate (L n)).rootMeasure =
      ξ.mass.restrict (Icc (-(N n : ℝ)) (N n : ℝ))) :
    let u (n : ℕ) := (v.spatialTruncate (L n)).withScalars
      (reciprocalPartial ξ b (N n)) 0 (le_refl 0)
    (∀ n, NaturalData (ξ.restrict (Icc (-(N n : ℝ)) (N n : ℝ)) measurableSet_Icc) (u n)) ∧
      ExtendedInitial.Converges u v := by
  let u (n : ℕ) := (v.spatialTruncate (L n)).withScalars (reciprocalPartial ξ b (N n)) 0 (le_refl 0)
  have h0 := v.spatialTruncate_converges h.2.2.1.2.2 hL
  refine ⟨fun n => (v.spatialTruncate (L n)).naturalData_of_closedTruncation_roots h.1.1 (N n)
    (hMass n), ?_⟩
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h.2.2.2.comp hN, ?_⟩
  have hδ (n : ℕ) : (u n).delta = (v.spatialTruncate (L n)).delta := by
    change (v.spatialTruncate (L n)).tailSquares + 0 = (v.spatialTruncate (L n)).delta
    rw [add_zero]
    rfl
  change Tendsto (fun n => (u n).delta) atTop (𝓝 v.delta)
  simp_rw [hδ]
  exact h0.2.2.2.2.2.2

/-- Lemma 6.2 at every integer cutoff above the fixed admissible cutoff.
Closed truncations include atoms at both endpoints. -/
theorem NaturalData.exists_closedTruncations_natural_and_converge {ξ : Configuration} {b : ℝ}
    {v : ExtendedInitial b} (h : NaturalData ξ v)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hbig : ∀ n, b < (N n : ℝ)) :
    ∃ u : ℕ → ExtendedInitial b,
      (∀ n, NaturalData (ξ.restrict (Icc (-(N n : ℝ)) (N n : ℝ)) measurableSet_Icc) (u n)) ∧
      ExtendedInitial.Converges u v := by
  let L (n : ℕ) := v.closedSpatialCutoff h.1.1 (N n : ℝ) (hbig n)
  have hLt := v.closedSpatialCutoff_tendsto h.1.1 (fun n => (N n : ℝ)) hbig
    (tendsto_natCast_atTop_atTop.comp hN)
  have hMass (n : ℕ) : (v.spatialTruncate (L n)).rootMeasure =
      ξ.mass.restrict (Icc (-(N n : ℝ)) (N n : ℝ)) := by
    change (v.closedSpatialTruncate h.1.1 (N n : ℝ) (hbig n)).rootMeasure = _
    rw [v.closedSpatialTruncate_rootMeasure h.1.1 (N n : ℝ) (hbig n), h.2.2.1.1]
  exact ⟨_, h.closedTruncations_natural_and_converge hN hLt hMass⟩

private theorem probabilityMeasure_eq_of_weakLimits {E : Type*}
    [TopologicalSpace E] [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} {ν₁ ν₂ : Measure E}
    (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (h₁ : IsProbabilityMeasure ν₁) (h₂ : IsProbabilityMeasure ν₂)
    (hw₁ : WeakLimit atTop μ ν₁) (hw₂ : WeakLimit atTop μ ν₂) : ν₁ = ν₂ := by
  let p (n : ℕ) : ProbabilityMeasure E := ⟨μ n, hμ n⟩
  let q₁ : ProbabilityMeasure E := ⟨ν₁, h₁⟩
  let q₂ : ProbabilityMeasure E := ⟨ν₂, h₂⟩
  have hlim₁ : Tendsto p atTop (𝓝 q₁) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw₁
  have hlim₂ : Tendsto p atTop (𝓝 q₂) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw₂
  exact congrArg (fun q : ProbabilityMeasure E => (q : Measure E))
    (tendsto_nhds_unique hlim₁ hlim₂)

/-- The universal fixed-cardinality entrance clause determines the positive
marginals of an arbitrary finite Dyson law, including repeated starts. -/
theorem FiniteDysonLaw.sameLawOn_positive {ξ : Configuration} {P Q : ConfigurationLaw}
    (hP : FiniteDysonLaw ξ P) (hQ : FiniteDysonLaw ξ Q) : SameLawOn (Ioi 0) P Q := by
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure Q := hQ.1
  obtain ⟨n, hn, _, ⟨ξN, PN, hN, hξlim⟩, hweakP⟩ := hP.2.2
  obtain ⟨m, hm, _, _, hweakQ⟩ := hQ.2.2
  have hnm : n = m := by exact_mod_cast hn.symm.trans hm
  subst m
  intro J hJ
  apply probabilityMeasure_eq_of_weakLimits
    (fun n => @isProbabilityMeasure_marginals J (PN n) (hN n).2.1)
    (isProbabilityMeasure_marginals J P) (isProbabilityMeasure_marginals J Q)
  · exact hweakP ξN PN hN hξlim J hJ
  · exact hweakQ ξN PN hN hξlim J hJ

theorem NaturalData.times_eq_positive {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (h : NaturalData ξ v) : v.times = Ioi 0 := by
  ext t
  simp [ExtendedInitial.times, h.2.2.1.2.2]

/-- Every natural finite law from A(i) agrees with the literal finite Dyson
entrance law on strictly positive observation times. -/
theorem TheoremAConstruction.sameLawOn_finiteNatural {Xi : DysonFamily}
    (hXi : TheoremAConstruction Xi) {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (h : NaturalData ξ v) (hfin : IsFiniteMeasure ξ.mass) :
    ∃ P : ConfigurationLaw, FiniteDysonLaw ξ P ∧ SameLawOn (Ioi 0) (Xi b v) P := by
  obtain ⟨P, hP, hD⟩ := finiteNaturalDysonKernelInput v ξ h hfin
  refine ⟨P, hP, ?_⟩
  rw [← h.times_eq_positive]
  exact ((hXi b h.1.1 v).1).sameLawOn hD

/-- Definition 6.3 is independent of the admissible natural cutoff.
The two measures agree on all positive-time cylinder laws. -/
theorem TheoremAConstruction.naturalData_sameLawOn {Xi : DysonFamily}
    (hXi : TheoremAConstruction Xi) {ξ : Configuration} {b c : ℝ}
    {v : ExtendedInitial b} {w : ExtendedInitial c}
    (hv : NaturalData ξ v) (hw : NaturalData ξ w) :
    SameLawOn (Ioi 0) (Xi b v) (Xi c w) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max b c)
  let N (n : ℕ) := n + k
  have hN : Tendsto N atTop atTop := tendsto_add_atTop_nat k
  have hbN (n : ℕ) : b < (N n : ℝ) :=
    ((le_max_left b c).trans_lt hk).trans_le (by dsimp [N]; exact_mod_cast Nat.le_add_left k n)
  have hcN (n : ℕ) : c < (N n : ℝ) :=
    ((le_max_right b c).trans_lt hk).trans_le (by dsimp [N]; exact_mod_cast Nat.le_add_left k n)
  obtain ⟨vN, hvN, hvlim⟩ := hv.exists_closedTruncations_natural_and_converge hN hbN
  obtain ⟨wN, hwN, hwlim⟩ := hw.exists_closedTruncations_natural_and_converge hN hcN
  let ζ (n : ℕ) := ξ.restrict (Icc (-(N n : ℝ)) (N n : ℝ)) measurableSet_Icc
  have hfin (n : ℕ) : IsFiniteMeasure (ζ n).mass := by
    let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    refine ⟨?_⟩
    change (ξ.mass.restrict (Icc (-(N n : ℝ)) (N n : ℝ))) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact isCompact_Icc.measure_lt_top
  have hsame (n : ℕ) : SameLawOn (Ioi 0) (Xi b (vN n)) (Xi c (wN n)) := by
    obtain ⟨P, hP, hDP⟩ := hXi.sameLawOn_finiteNatural (hvN n) (hfin n)
    obtain ⟨Q, hQ, hDQ⟩ := hXi.sameLawOn_finiteNatural (hwN n) (hfin n)
    intro J hJ
    exact (hDP J hJ).trans ((hP.sameLawOn_positive hQ J hJ).trans (hDQ J hJ).symm)
  intro J hJ
  have hPb : IsProbabilityMeasure (Xi b v) := (hXi b hv.1.1 v).1.1
  have hPc : IsProbabilityMeasure (Xi c w) := (hXi c hw.1.1 w).1.1
  have hPN (n : ℕ) : IsProbabilityMeasure (marginals J (Xi b (vN n))) :=
    @isProbabilityMeasure_marginals J (Xi b (vN n)) (hXi b hv.1.1 (vN n)).1.1
  have hvL := ((hXi b hv.1.1 v).2.2.2 vN hvlim).2 J (hv.times_eq_positive ▸ hJ)
  have hwL := ((hXi c hw.1.1 w).2.2.2 wN hwlim).2 J (hw.times_eq_positive ▸ hJ)
  apply probabilityMeasure_eq_of_weakLimits hPN
    (@isProbabilityMeasure_marginals J (Xi b v) hPb)
    (@isProbabilityMeasure_marginals J (Xi c w) hPc) hvL
  intro f
  exact (hwL f).congr' (Eventually.of_forall fun n =>
    congrArg (fun μ : Measure (J → Configuration) => ∫ x, f x ∂μ) (hsame n J hJ).symm)

end InfiniteDyson
