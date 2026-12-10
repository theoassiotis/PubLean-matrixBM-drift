module
public import MatrixBMDrift.AppendixAGlobalCompactConsistency
public import MatrixBMDrift.AppendixAGlobalExhaustion

/-! # Compact SDE systems retaining the coefficients needed for gluing -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

structure AppendixChartSystem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (b₀ σ₀ : Row n → Row n) (K : Set (Row n)) (ξ : Ω → Row n) where
  b : Row n → Row n
  σ : Row n → Row n
  Lb : ℝ≥0
  Lσ : ℝ≥0
  Cσ : ℝ≥0
  b_lipschitz : ∀ i, LipschitzWith Lb (fun x => b x i)
  σ_lipschitz : ∀ i, LipschitzWith Lσ (fun x => σ x i)
  σ_bound : ∀ x i, ‖σ x i‖ ≤ (Cσ:ℝ)
  b_eq : EqOn b b₀ K
  σ_eq : EqOn σ σ₀ K
  Y : Time → Ω → Row n
  J : Time → Ω → Row n
  solution : IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b σ ξ Y
  J_adapted : StronglyAdapted ℱ J
  J_continuous : ∀ᵐ ω ∂P, Continuous (fun t => J t ω)
  J_ito : ∀ i T, ∃ H : predictableL2Closure ℱ P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) T ∧
    (fun ω => J T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H
  prefix_equation : ∀ᵐ ω ∂P, ∀ T, (∀ t ≤ T, Y t ω ∈ K) → ∀ i,
    Y T ω i = ξ ω i + (∫ r in Ioc (0:ℝ) (T:ℝ), b₀ (Y r.toNNReal ω) i)+J T ω i

/-- The compact extensions are genuine bounded Lipschitz systems, with all
canonical stochastic integrals retained rather than assumed. -/
theorem DiffusionFamily.IsAdmissible.nonempty_appendixChartSystem
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) (K : Set (Row n)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hinside : K ⊆ appendixRegularDomain D rate)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (ξ : Ω → Row n) (hξ : StronglyMeasurable[ℱ 0] ξ) (hξK : ∀ᵐ ω ∂P, ξ ω ∈ K) :
    Nonempty (AppendixChartSystem B hB ℱ hBa hind (appendixSingularDrift D rate)
      (@appendixDiffusionCoefficient D n) K ξ) := by
  obtain ⟨Lb,Lσ,Cb,Cσ,b,σ,hbL,hσL,hbB,hσB,hbEq,hσEq⟩ :=
    hD.appendix_compact_coefficient_extensions rate hr K hK hconv hinside
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Row n => x) K)
  have hξ2 (i : Fin n) : MemLp (fun ω => ξ ω i) 2 P := by
    apply MemLp.of_bound (((continuous_apply i).comp_stronglyMeasurable hξ).mono (ℱ.le 0)).aestronglyMeasurable C
    filter_upwards [hξK] with ω hω
    exact (norm_le_pi_norm (ξ ω) i).trans (hC _ hω)
  obtain ⟨Y,J,hYa,hYc,hY2,hY0,hJa,hJc,hJcoord,hrec,hYI,hcap⟩ :=
    exists_bounded_lipschitz_vector_global_sde n B hB ℱ hBa hind b σ
      Lb Lσ hbL hσL Cb Cσ hbB hσB ξ hξ hξ2
  refine ⟨⟨b,σ,Lb,Lσ,Cσ,hbL,hσL,hσB,hbEq,hσEq,Y,J,
    ⟨hYa,hYc,hY2,hY0,hYI⟩,hJa,hJc,(fun i T => (hJcoord i).2.2.1 T),?_⟩⟩
  filter_upwards [hrec] with ω hω T hstay i
  rw [← appendix_extension_drift_integral_eq_on_prefix D rate K b hbEq (fun t => Y t ω) T hstay i]
  exact hω T i

/-- Two systems for nested charts agree through the smaller chart exit, which
is independent of which system computes it. -/
theorem AppendixChartSystem.nested_consistency {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {K L : Set (Row n)} {ξ : Ω → Row n}
    (S : AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ K ξ)
    (R : AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ L ξ)
    (hK : IsCompact K) (hKL : K ⊆ L) (hξK : ∀ᵐ ω ∂P, ξ ω ∈ K) (T : Time) :
    ∀ᵐ ω ∂P, appendixCompactExit K S.Y T ω = appendixCompactExit K R.Y T ω ∧
      ∀ s ≤ appendixCompactExit K S.Y T ω, S.Y s ω = R.Y s ω := by
  exact appendix_compact_extensions_consistent B hB ℱ hBa hind S.b S.σ R.b R.σ
    (continuous_pi (fun i => (R.b_lipschitz i).continuous))
    (continuous_pi (fun i => (R.σ_lipschitz i).continuous))
    S.Cσ R.Cσ S.σ_bound R.σ_bound S.Lb S.Lσ S.b_lipschitz S.σ_lipschitz K hK
    (fun x hx => (R.b_eq (hKL hx)).trans (S.b_eq hx).symm)
    (fun x hx => (R.σ_eq (hKL hx)).trans (S.σ_eq hx).symm)
    ξ hξK S.Y R.Y S.solution R.solution T

end MatrixBMDrift
