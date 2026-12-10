module

public import MatrixBMDrift.SpectralPathTilt
public import MatrixBMDrift.ConditionedLimit
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictSupport







@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace MatrixBMDrift
noncomputable section

private theorem continuous_mem_open_iff_dense_gap {H E : Type*}
    [TopologicalSpace H] [CompactSpace H] [Nonempty H] [PseudoMetricSpace E]
    (d : ℕ → H) (hd : DenseRange d) {S : Set E} (hS : IsOpen S) (hSc : Sᶜ.Nonempty)
    (f : H → E) (hf : Continuous f) :
    (∀ t, f t ∈ S) ↔ ∃ n : ℕ, ∀ j, 1 / (↑n + 1 : ℝ) ≤ Metric.infDist (f (d j)) Sᶜ := by
  let g (t : H) := Metric.infDist (f t) Sᶜ
  have hg : Continuous g := (Metric.continuous_infDist_pt Sᶜ).comp hf
  have hp (t : H) : f t ∈ S ↔ 0 < g t := by
    simpa only [g, mem_compl_iff, not_not] using
      (hS.isClosed_compl.notMem_iff_infDist_pos hSc : f t ∉ Sᶜ ↔ 0 < Metric.infDist (f t) Sᶜ)
  constructor
  · intro hs
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((hp t).mp (hs t))
    exact ⟨n, fun j => hn.le.trans (ht (mem_univ (d j)))⟩
  · rintro ⟨n, hn⟩ t
    let C : Set H := {p | 1 / (↑n + 1 : ℝ) ≤ g p}
    have hC : IsClosed C := isClosed_le continuous_const hg
    have hdC : range d ⊆ C := by rintro _ ⟨j, rfl⟩; exact hn j
    have htC : t ∈ C := closure_minimal hdC hC (hd t)
    exact (hp t).mpr ((one_div_pos.mpr (by positivity : (0 : ℝ) < ↑n + 1)).trans_le htC)

/-- Finite-horizon absolute continuity transfers an all-time open-state event
between almost surely continuous versions on a compact time domain. -/
theorem ae_forall_mem_open_of_pathLaw_absolutelyContinuous {Ω Ω' H E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace H]
    [CompactSpace H] [Nonempty H] [SeparableSpace H]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (Q : Measure Ω') (X : H → Ω → E) (Y : H → Ω' → E)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYC : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (hAC : P.map (fun ω t => X t ω) ≪ Q.map (fun ω t => Y t ω))
    {S : Set E} (hS : IsOpen S) (hYS : ∀ᵐ ω ∂Q, ∀ t, Y t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ S := by
  rcases Sᶜ.eq_empty_or_nonempty with hSc | hSc
  · have hs : S = univ := by simpa only [compl_compl, compl_empty] using congrArg compl hSc
    simp [hs]
  obtain ⟨d, hd⟩ := exists_dense_seq H
  let good : Set (H → E) := {z | ∃ n : ℕ, ∀ j, 1 / (↑n + 1 : ℝ) ≤ Metric.infDist (z (d j)) Sᶜ}
  have hGood : MeasurableSet good := by
    have he : good = ⋃ n : ℕ, ⋂ j : ℕ,
        {z : H → E | 1 / (↑n + 1 : ℝ) ≤ Metric.infDist (z (d j)) Sᶜ} := by
      ext z
      simp only [good, mem_ofPred_eq, mem_iUnion, mem_iInter]
    rw [he]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun j => measurableSet_le
      measurable_const ((Metric.continuous_infDist_pt Sᶜ).measurable.comp (measurable_pi_apply (d j)))
  have hXm : Measurable (fun ω t => X t ω) := Measurable.of_eval hX
  have hYm : Measurable (fun ω t => Y t ω) := Measurable.of_eval hY
  have hQ : ∀ᵐ z ∂Q.map (fun ω t => Y t ω), z ∈ good := by
    apply (ae_map_iff hYm.aemeasurable hGood).mpr
    filter_upwards [hYC, hYS] with ω hc hs
    exact (continuous_mem_open_iff_dense_gap d hd hS hSc _ hc).mp hs
  have hP : ∀ᵐ ω ∂P, (fun t => X t ω) ∈ good :=
    (ae_map_iff hXm.aemeasurable hGood).mp (hAC.ae_le hQ)
  filter_upwards [hXC, hP] with ω hc hs
  exact (continuous_mem_open_iff_dense_gap d hd hS hSc _ hc).mpr hs

/-- Compact windows bounded away from zero exhaust every positive time. -/
def positiveTimeWindow (m : ℕ) : Set Time := Icc ((m : Time) + 1)⁻¹ ((m : Time) + 1)

private theorem positiveTimeWindow_nonempty (m : ℕ) : (positiveTimeWindow m).Nonempty := by
  have hm : (1 : Time) ≤ (m : Time) + 1 := le_add_of_nonneg_left bot_le
  exact ⟨_, (inv_le_one_of_one_le₀ hm).trans hm, le_rfl⟩

/-- Absolute continuity of every finite-horizon evaluation-path law preserves
simultaneous membership at all positive times in an open state set. -/
theorem ae_forall_pos_mem_open_of_horizon_absolutelyContinuous {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (Q : Measure Ω') (X : Time → Ω → E) (Y : Time → Ω' → E)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYC : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (hAC : ∀ T : Time, P.map (fun ω (s : Iic T) => X s ω) ≪
      Q.map (fun ω (s : Iic T) => Y s ω))
    {S : Set E} (hS : IsOpen S) (hYS : ∀ᵐ ω ∂Q, ∀ t > 0, Y t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ t > 0, X t ω ∈ S := by
  have hw (m : ℕ) : ∀ᵐ ω ∂P, ∀ t : positiveTimeWindow m, X t ω ∈ S := by
    let _ : CompactSpace (positiveTimeWindow m) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    let _ : Nonempty (positiveTimeWindow m) := (positiveTimeWindow_nonempty m).to_subtype
    let T : Time := (m : Time) + 1
    let r : (Iic T → E) → positiveTimeWindow m → E := fun w s => w ⟨s.val, s.property.2⟩
    have hr : Measurable r := Measurable.of_eval fun s => measurable_pi_apply _
    have hac := (hAC T).map hr
    rw [Measure.map_map hr (Measurable.of_eval fun s => hX s),
      Measure.map_map hr (Measurable.of_eval fun s => hY s)] at hac
    apply ae_forall_mem_open_of_pathLaw_absolutelyContinuous P Q
      (fun s : positiveTimeWindow m => X s) (fun s : positiveTimeWindow m => Y s)
      (fun s => hX s) (fun s => hY s)
      (hXC.mono fun _ hc => hc.comp continuous_subtype_val)
      (hYC.mono fun _ hc => hc.comp continuous_subtype_val) hac hS
    exact hYS.mono fun ω hs t => hs t (lt_of_lt_of_le (inv_pos.mpr (by positivity)) t.property.1)
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ t : positiveTimeWindow m, X t ω ∈ S := ae_all_iff.mpr hw
  filter_upwards [hall] with ω hω t ht
  obtain ⟨m, hm⟩ := exists_nat_ge (max t t⁻¹)
  have hu : max t t⁻¹ ≤ (m : Time) + 1 := hm.trans (le_add_of_nonneg_right bot_le)
  have hl : ((m : Time) + 1)⁻¹ ≤ t :=
    (inv_le_comm₀ (by positivity) ht).mpr ((le_max_right _ _).trans hu)
  exact hω m ⟨t, hl, (le_max_left _ _).trans hu⟩

/-- Recover matrix continuity from the continuous real and imaginary Brownian coordinates. -/
theorem IsComplexMatrixBrownian.ae_continuous
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) :
    ∀ᵐ ω ∂P, Continuous (fun t => B t ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : (Fin k × Fin n) × Bool,
      Continuous (fun t => realCoordinate (B t ω) i) :=
    ae_all_iff.mpr (fun i => (h.2.2.1 i).cont)
  filter_upwards [hall] with ω hω
  apply continuous_matrix
  intro i j
  have hr : Continuous (fun t => (B t ω i j).re) := hω ((i, j), false)
  have hi : Continuous (fun t => (B t ω i j).im) := hω ((i, j), true)
  convert (Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul continuous_const) using 1
  funext t
  exact (Complex.re_add_im (B t ω i j)).symm

/-- Every drifted matrix horizon law is absolutely continuous with respect
to the corresponding centered matrix horizon law. -/
theorem IsComplexMatrixBrownian.map_path_drift_absolutelyContinuous
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (M : CMatrix k n) (T : Time) :
    P.map (fun ω (s : Iic T) => B s ω + (s.val : ℝ) • M) ≪
      P.map (fun ω (s : Iic T) => B s ω) := by
  have hm : Measurable (fun ω (s : Iic T) => B s ω) := Measurable.of_eval fun s => h.2.1 s
  have ha := (withDensity_absolutelyContinuous P (fun ω => ENNReal.ofReal
    (Real.exp (((Mᴴ * B T ω).trace).re - driftEnergy M * (T : ℝ) / 2)))).map hm
  rw [h.map_path_drift M T] at ha
  exact ha

/-- Centered matrix boundary non-hitting transfers to deterministic matrix drift.
The conclusion is one almost-sure event simultaneously over all positive times. -/
theorem IsComplexMatrixBrownian.ae_drift_mem_open_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (M : CMatrix k n) {S : Set (CMatrix k n)} (hS : IsOpen S)
    (hcenter : ∀ᵐ ω ∂P, ∀ t > 0, B t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ t > 0, B t ω + (t : ℝ) • M ∈ S := by
  let _ : PseudoMetricSpace (CMatrix k n) :=
    inferInstanceAs (PseudoMetricSpace (Fin k → Fin n → ℂ))
  apply ae_forall_pos_mem_open_of_horizon_absolutelyContinuous P P
    (fun t ω => B t ω + (t : ℝ) • M) B
    (fun t => (h.2.1 t).add measurable_const) (h.2.1)
    (h.ae_continuous.mono fun _ hc => hc.add (continuous_subtype_val.smul continuous_const))
    h.ae_continuous (fun T => h.map_path_drift_absolutelyContinuous M T) hS hcenter

attribute [local irreducible] gram ascendingEigenvalues

/-- The same transfer applies to any open spectral state set. -/
theorem IsComplexMatrixBrownian.ae_drift_spectrum_mem_open_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (M : CMatrix k n) {S : Set (ClosedChamber n)} (hS : IsOpen S)
    (hcenter : ∀ᵐ ω ∂P, ∀ t > 0, ascendingEigenvalues (gram (B t ω)) ∈ S) :
    ∀ᵐ ω ∂P, ∀ t > 0, ascendingEigenvalues (driftedGram B M t ω) ∈ S := by
  have hc : Continuous (fun A : CMatrix k n => ascendingEigenvalues (gram A)) :=
    (continuous_ascendingEigenvalues n).comp continuous_gram
  exact h.ae_drift_mem_open_of_centered M (hc.isOpen_preimage _ hS) hcenter

/-- Positivity and simplicity of the entire positive-time drifted spectrum
follow from the corresponding centered non-hitting statement. -/
theorem IsComplexMatrixBrownian.ae_drift_spectrum_positiveChamber_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (M : CMatrix k n)
    (hcenter : ∀ᵐ ω ∂P, ∀ t > 0, (ascendingEigenvalues (gram (B t ω))).val ∈ positiveChamber n) :
    ∀ᵐ ω ∂P, ∀ t > 0, (ascendingEigenvalues (driftedGram B M t ω)).val ∈ positiveChamber n := by
  have hpos : IsOpen (positiveChamber n) := isOpen_orderedIn isOpen_Ioi
  exact h.ae_drift_spectrum_mem_open_of_centered M
    (hpos.preimage continuous_subtype_val) hcenter

end
end MatrixBMDrift
