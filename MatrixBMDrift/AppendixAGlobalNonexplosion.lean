module
public import MatrixBMDrift.AppendixAGlobalNonexplosionProbability
public import MatrixBMDrift.AppendixAGlobalMaximalUniqueness

/-! # Global original-coefficient equation from the actual maximal solution -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift.AppendixMaximalLocalSDE
variable {D : DiffusionFamily} {n : ℕ} {rate x : Row n}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind)

/-- Infinite lifetime makes the exact local equation global. Every entire
finite prefix still equals a retained compact solution and its canonical Itô
integral; the noise is not introduced through a representation assumption. -/
theorem global_equation_of_lifetime_eq_top (hn : 0 < n)
    (hglobal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) :
    ∀ᵐ ω ∂P,
      Continuous (fun t => S.path t ω) ∧ Continuous (fun t => S.noise t ω) ∧
      (∀ t, S.path t ω ∈ positiveChamber n) ∧
      ∀ T : Time, ∃ k, T < S.clock k ω ∧
        (∀ s ≤ T, S.path s ω = (S.system k).Y s ω ∧ S.noise s ω = (S.system k).J s ω ∧
          (S.system k).Y s ω ∈ appendixCompactChart n (S.k₀+k) ∧
          (S.system k).σ (S.path s ω) = appendixDiffusionCoefficient D (S.path s ω)) ∧
        ∀ i, S.path T ω i = x i +
          (∫ r in Ioc (0:ℝ) (T:ℝ), appendixSingularDrift D rate (S.path r.toNNReal ω) i)+S.noise T ω i := by
  filter_upwards [S.local_equation,S.lifetime_properties hn,hglobal] with ω he hp hlife
  have ht (t : Time) : (t:ℝ≥0∞) < S.lifetime ω := by rw [hlife]; exact ENNReal.coe_lt_top
  exact ⟨continuous_iff_continuousAt.mpr (fun t => (he.1 t (ht t)).1),
    continuous_iff_continuousAt.mpr (fun t => (he.1 t (ht t)).2),
    fun t => hp.2.2.2 t (ht t),fun T => he.2 T (ht T)⟩

/-- Once the lifetime is infinite, same-basis uniqueness holds at all times,
including equality of the actual retained canonical noise. -/
theorem global_pathwise_unique_of_lifetime_eq_top
    (R : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind) (hn : 0 < n)
    (hglobal : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) :
    ∀ᵐ ω ∂P, R.lifetime ω = ⊤ ∧ ∀ t : Time,
      S.path t ω = R.path t ω ∧ S.noise t ω = R.noise t ω := by
  filter_upwards [S.maximal_pathwise_unique R hn,hglobal] with ω hu hlife
  refine ⟨hu.1 ▸ hlife,fun t => hu.2 t ?_⟩
  rw [hlife]
  exact ENNReal.coe_lt_top

/-- Under the checked positive-chamber hypotheses, the actual equation (50)
holds at every time and every finite prefix is an actual canonical chart. -/
theorem global_equation (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hn : 0 < n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P) :
    ∀ᵐ ω ∂P,
      Continuous (fun t => S.path t ω) ∧ Continuous (fun t => S.noise t ω) ∧
      (∀ t, S.path t ω ∈ positiveChamber n) ∧
      ∀ T : Time, ∃ k, T < S.clock k ω ∧
        (∀ s ≤ T, S.path s ω = (S.system k).Y s ω ∧ S.noise s ω = (S.system k).J s ω ∧
          (S.system k).Y s ω ∈ appendixCompactChart n (S.k₀+k) ∧
          (S.system k).σ (S.path s ω) = appendixDiffusionCoefficient D (S.path s ω)) ∧
        ∀ i, S.path T ω i = x i +
          (∫ r in Ioc (0:ℝ) (T:ℝ), appendixSingularDrift D rate (S.path r.toNNReal ω) i)+S.noise T ω i :=
  S.global_equation_of_lifetime_eq_top hn
    (S.lifetime_eq_top hD hAO hI hentrance hn horder hr hYW hcross hjoint)

end MatrixBMDrift.AppendixMaximalLocalSDE

namespace MatrixBMDrift

/-- The checked positive-chamber assumptions give a global same-basis solution
of (50), with actual compact-solution canonical noise. All choices of the
compact extensions yield indistinguishable state and noise processes. -/
theorem DiffusionFamily.IsAdmissible.exists_unique_appendix_globalSDE
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} (hn : 0 < n) (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hYW : ∀ i, YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))))
    (x : Row n) (hx : x ∈ positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P) :
    ∃ S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
      StronglyAdapted ℱ S.path ∧ StronglyAdapted ℱ S.noise ∧
      S.path 0 =ᵐ[P] (fun _ => x) ∧ (∀ᵐ ω ∂P, S.lifetime ω = ⊤) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => S.path t ω) ∧ Continuous (fun t => S.noise t ω) ∧
        (∀ t, S.path t ω ∈ positiveChamber n) ∧
        ∀ T i, S.path T ω i = x i +
          (∫ r in Ioc (0:ℝ) (T:ℝ), appendixSingularDrift D rate (S.path r.toNNReal ω) i)+S.noise T ω i) ∧
      ∀ R : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind,
        ∀ᵐ ω ∂P, R.lifetime ω = ⊤ ∧ ∀ t : Time,
          S.path t ω = R.path t ω ∧ S.noise t ω = R.noise t ω := by
  obtain ⟨S⟩ := hD.exists_appendix_maximal_localSDE hI hentrance hn rate horder hr x hx
    P B hB ℱ hBa hind
  have hglobal := S.lifetime_eq_top hD hAO hI hentrance hn horder hr hYW hcross hjoint
  refine ⟨S,S.path_stronglyAdapted,S.noise_stronglyAdapted,S.initial_value hn,hglobal,?_,
    fun R => S.global_pathwise_unique_of_lifetime_eq_top R hn hglobal⟩
  filter_upwards [S.global_equation hD hAO hI hentrance hn horder hr hYW hcross hjoint] with ω he
  refine ⟨he.1,he.2.1,he.2.2.1,?_⟩
  intro T
  obtain ⟨k,hk,hprefix,heq⟩ := he.2.2.2 T
  exact heq

end MatrixBMDrift
