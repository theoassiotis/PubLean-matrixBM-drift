module
public import MatrixBMDrift.AppendixAGlobalCutoff

/-!
# Actual strong SDEs for compact Appendix-A coefficient extensions

The extensions agree exactly with (50) on the supplied convex compact chart.
The theorem constructs their actual stochastic integral classes on the original
Brownian basis and proves same-basis pathwise uniqueness. Chart exhaustion,
nonexplosion and identification with the conditioned diffusion remain separate.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- The actual canonical Itô equation for a diagonal coupled vector SDE. -/
def AppendixDiagonalItoEquation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : Row n → Row n) (Y : Time → Ω → Row n) : Prop :=
  ∀ i T, ∃ H : predictableL2Closure ℱ P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => σ (Y t ω) i) T ∧
    (fun ω => Y T ω i - Y 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H

/-- A continuous strong solution in the exact canonical integral convention. -/
def IsAppendixDiagonalStrongSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : Row n → Row n) (ξ : Ω → Row n) (Y : Time → Ω → Row n) : Prop :=
  StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
    (∀ i t, MemLp (fun ω => Y t ω i) 2 P) ∧ Y 0 =ᵐ[P] ξ ∧
    AppendixDiagonalItoEquation B hB ℱ hBa hind b σ Y

/-- Actual same-basis wellposedness of bounded global coefficient extensions
of equation (50), on every convex compact regular chart. -/
theorem DiffusionFamily.IsAdmissible.exists_appendix_compact_strongSolution
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) (K : Set (Row n)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hinside : K ⊆ appendixRegularDomain D rate)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (ξ : Ω → Row n) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hξK : ∀ᵐ ω ∂P, ξ ω ∈ K) :
    ∃ b σ : Row n → Row n, ∃ Y : Time → Ω → Row n,
      EqOn b (appendixSingularDrift D rate) K ∧
      EqOn σ (@appendixDiffusionCoefficient D n) K ∧
      IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b σ ξ Y ∧
      ∀ Z : Time → Ω → Row n,
        IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b σ ξ Z →
          ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω := by
  obtain ⟨Lb, Lσ, Cb, Cσ, b, σ, hbL, hσL, hbB, hσB, hbEq, hσEq⟩ :=
    hD.appendix_compact_coefficient_extensions rate hr K hK hconv hinside
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Row n => x) K)
  have hξ2 (i : Fin n) : MemLp (fun ω => ξ ω i) 2 P := by
    apply MemLp.of_bound (((continuous_apply i).comp_stronglyMeasurable hξ).mono (ℱ.le 0)).aestronglyMeasurable C
    filter_upwards [hξK] with ω hω
    exact (norm_le_pi_norm (ξ ω) i).trans (hC _ hω)
  obtain ⟨Y, J, hsol, huniq⟩ := exists_bounded_lipschitz_vector_global_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind b σ Lb Lσ hbL hσL Cb Cσ hbB hσB ξ hξ hξ2
  rcases hsol with ⟨hYa, hYc, hY2, hY0, hJa, hJc, hJcoord, hrec, hYI, hcap⟩
  refine ⟨b, σ, Y, hbEq, hσEq, ⟨hYa, hYc, hY2, hY0, hYI⟩, ?_⟩
  intro Z hZ
  exact huniq Z hZ.1 hZ.2.1 hZ.2.2.1 hZ.2.2.2.1 hZ.2.2.2.2

/-- Before leaving the chart, the drift integral of an extension is literally
the drift integral of equation (50), on the same sample path. -/
theorem appendix_extension_drift_integral_eq_on_prefix {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (K : Set (Row n)) (b : Row n → Row n)
    (hb : EqOn b (appendixSingularDrift D rate) K) (Y : Time → Row n)
    (T : Time) (hY : ∀ t ≤ T, Y t ∈ K) (i : Fin n) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal) i) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), appendixSingularDrift D rate (Y r.toNNReal) i := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact congrFun (hb (hY r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))) i

/-- The compact-chart construction also supplies a continuous genuine Itô
integral. On every path prefix remaining in the chart, the full equation has
exactly the original Appendix-A drift; its noise equals the original noise
at every time of that prefix. This is the local SDE family needed for stopping
and exhaustion, without a claim of nonexplosion. -/
theorem DiffusionFamily.IsAdmissible.exists_appendix_compact_prefixSDE
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) (K : Set (Row n)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hinside : K ⊆ appendixRegularDomain D rate)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (ξ : Ω → Row n) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hξK : ∀ᵐ ω ∂P, ξ ω ∈ K) :
    ∃ b σ : Row n → Row n, ∃ Y J : Time → Ω → Row n,
      EqOn b (appendixSingularDrift D rate) K ∧
      EqOn σ (@appendixDiffusionCoefficient D n) K ∧
      IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b σ ξ Y ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) T ∧
        (fun ω => J T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ T, (∀ t ≤ T, Y t ω ∈ K) → ∀ i,
        Y T ω i = ξ ω i +
          (∫ r in Ioc (0 : ℝ) (T : ℝ), appendixSingularDrift D rate (Y r.toNNReal ω) i) + J T ω i) := by
  obtain ⟨Lb, Lσ, Cb, Cσ, b, σ, hbL, hσL, hbB, hσB, hbEq, hσEq⟩ :=
    hD.appendix_compact_coefficient_extensions rate hr K hK hconv hinside
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Row n => x) K)
  have hξ2 (i : Fin n) : MemLp (fun ω => ξ ω i) 2 P := by
    apply MemLp.of_bound (((continuous_apply i).comp_stronglyMeasurable hξ).mono (ℱ.le 0)).aestronglyMeasurable C
    filter_upwards [hξK] with ω hω
    exact (norm_le_pi_norm (ξ ω) i).trans (hC _ hω)
  obtain ⟨Y, J, hYa, hYc, hY2, hY0, hJa, hJc, hJcoord, hrec, hYI, hcap⟩ :=
    exists_bounded_lipschitz_vector_global_sde n B hB ℱ hBa hind b σ
      Lb Lσ hbL hσL Cb Cσ hbB hσB ξ hξ hξ2
  refine ⟨b, σ, Y, J, hbEq, hσEq, ⟨hYa, hYc, hY2, hY0, hYI⟩, hJa, hJc,
    (fun i T => (hJcoord i).2.2.1 T), ?_⟩
  filter_upwards [hrec] with ω hω T hstay i
  rw [← appendix_extension_drift_integral_eq_on_prefix D rate K b hbEq (fun t => Y t ω) T hstay i]
  exact hω T i

end MatrixBMDrift
