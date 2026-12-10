module

public import MatrixBMDrift.CanonicalReflectedCompatibility
public import MatrixBMDrift.Section4StrongBesqBasis

/-! Measurable Stieltjes versions of the original supplied pushes on the
same probability space, adapted after ambient-relative null augmentation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon InterlacingDiffusions.Stochastic.ScalarStartLaw
open MatrixBougerol.RelativeNullAugmentation
namespace MatrixBMDrift

/-- Evaluation of the actual canonical Stieltjes version is Borel, including
its exceptional nonmonotone-path default. -/
theorem section5RightEdgeArrayAdapter_measurable_stieltjes_eval (t : Time) :
    Measurable (fun f : C(Time,ℝ) => canonicalPathRegulator (ContinuousMap.id ℝ) f t) := by
  classical
  have hmono : MeasurableSet {f : C(Time,ℝ) | Monotone (fun s => f s)} := by
    exact (isClosed_monotone.preimage (continuous_pi fun s => continuous_eval_const s)).measurableSet
  have he : (fun f : C(Time,ℝ) => canonicalPathRegulator (ContinuousMap.id ℝ) f t)=
      fun f => if Monotone (fun s => f s) then f t else 0 := by
    funext f
    simp only [canonicalPathRegulator,ContinuousMap.id_apply]
    split_ifs <;> rfl
  rw [he]
  exact Measurable.ite hmono (ContinuousMap.measurable_eval t) measurable_const

/-- Every original adapted, continuous monotone push has an actual
Stieltjes version on the same sample space. Its evaluations are measurable
and adapted in the ambient-relative augmentation, and one event identifies
them with the original supplied push at every time. -/
theorem section5RightEdgeArrayAdapter_exists_stieltjes_version
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration Time mΩ) (K : Time → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hK : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) ∧ Monotone (fun t => K t ω)) :
    ∃ L : Ω → StieltjesFunction Time,
      (∀ t, Measurable (fun ω => L ω t)) ∧
      StronglyAdapted (relativeFiltration P ℱ) (fun t ω => L ω t) ∧
      (∀ ω, Continuous (L ω)) ∧ (∀ᵐ ω ∂P, ∀ t, L ω t=K t ω) := by
  obtain ⟨V,hV,hRead⟩ := exists_measurable_lowerContinuousPath P K
    (fun t => ((hKa t).mono (ℱ.le t)).measurable) (hK.mono fun _ h => h.1)
  let L (ω : Ω) := canonicalPathRegulator (ContinuousMap.id ℝ) (V ω)
  have hEq : ∀ᵐ ω ∂P, ∀ t, L ω t=K t ω := by
    filter_upwards [hRead,hK] with ω he hk
    have hm : Monotone (fun t => V ω t) := by
      intro s t hst
      change V ω s≤V ω t
      rw [he s,he t]
      exact hk.2 hst
    intro t
    exact (congrFun (canonicalPathRegulator_eq hm) t).trans (he t)
  have hLm (t : Time) : Measurable (fun ω => L ω t) :=
    (section5RightEdgeArrayAdapter_measurable_stieltjes_eval t).comp hV
  refine ⟨L,hLm,?_,?_,hEq⟩
  · intro t
    exact stronglyMeasurable_of_ae_eq P (ℱ t) (hLm t) (hKa t) (hEq.mono fun _ h => h t)
  · intro ω
    dsimp only [L,canonicalPathRegulator]
    split_ifs
    · exact (V ω).continuous
    · exact continuous_const

end MatrixBMDrift
