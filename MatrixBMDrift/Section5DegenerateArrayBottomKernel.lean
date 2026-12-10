module

public import MatrixBMDrift.Section5DegenerateArrayAdjacent
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.LifetimeWeakLaw

/-! The unperturbed rank-one law is the actual conservative scalar law,
independently of the Brownian space used in its construction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ScalarWeakLaw
attribute [local instance] constructedScalarMeasure_probability
namespace MatrixBMDrift

theorem degeneratePrimalSemigroup_rankOne {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b) (t : Time) :
    (degeneratePrimalSemigroup R hE 0).kernel t =
      scalarBottomRowKernel ((degeneratePrimalFamily R).interiorTransition R t) := by
  change degeneratePrimalDoobKernel R 0 t = _
  rw [degeneratePrimalDoobKernel]
  have he : (1 : ℝ≥0∞) = fellerDoobEigenvalue 0 t := (fellerDoobEigenvalue_zero_rate t).symm
  rw [he]
  ext1 x
  rw [actualFellerKMDoobKernel_apply _ _ _ _ _ t 0 _ (measurable_degeneratePrimalWeight a b 0)]
  simp only [neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,degeneratePrimalWeight,
    mul_one,div_one]
  rw [withDensity_const,one_smul]
  exact congrArg (fun K => K x) (actualFellerKMKernel_rankOne
    (degeneratePrimalFamily R) R constructedScalarFiltration_null_initial zero_lt_one zero_lt_one t)

/-- The reference family's scalar kernels agree with the fixed family
used by the degenerate determinant semigroups. -/
theorem degeneratePrimalFamily_interiorTransition_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {E : ScalarInteriorExhaustion (Ioi 0) (1 : ℝ)}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (t : Time) :
    F.interiorTransition R t = (degeneratePrimalFamily R).interiorTransition R t := by
  ext1 x
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_injective
  rw [F.interiorTransition_map R,(degeneratePrimalFamily R).interiorTransition_map R]
  change (F.interior x).killedLaw t = ((degeneratePrimalFamily R).interior x).killedLaw t
  exact regular_lifetime_killedLaw_eq hB constructedScalarBrownian_isBrownianReal ℱ
    constructedScalarFiltration hBa constructedScalarBrownian_adapted hind
    constructedScalarBrownian_indep_past hNull
    (fun N _ hN => constructedScalarFiltration_null_initial N hN)
    R (F.interior x) ((degeneratePrimalFamily R).interior x) t

/-- The native one-particle transition is the scalar transition in its
literal single coordinate, including the identity transition at zero. -/
theorem degenerateArrayPrimalSemigroup_scalar {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (t : Time) (x : Ioi (0 : ℝ)) :
    (degenerateArrayPrimalSemigroup R hE 0).kernel t (fun _ => x.val) =
      (((degeneratePrimalFamily R).interiorTransition R t) x).map
        (fun z => (fun _ : Fin 1 => z.val)) := by
  let e := scalarBottomRowEquiv (Ioi (0 : ℝ))
  by_cases ht : t = 0
  · subst t
    rw [(degenerateArrayPrimalSemigroup R hE 0).zero,
      (degeneratePrimalFamily R).interiorTransition_zero R,Kernel.id_apply,Kernel.id_apply]
    exact (Measure.map_dirac' (Measurable.of_eval fun _ => measurable_subtype_coe) x).symm
  · change ((degeneratePrimalSemigroup R hE 0).extendThrough Subtype.val
      (degenerateArrayRetraction 1) measurable_subtype_coe
      (measurable_degenerateArrayRetraction 1) (fun _ => degenerateArrayRetraction_coe _)).kernel
      t (e x).val = _
    rw [MarkovSemigroup.extendThrough_apply _ _ _ _ _ _ (pos_iff_ne_zero.mpr ht),
      degenerateArrayRetraction_coe,degeneratePrimalSemigroup_rankOne]
    rw [scalarBottomRowKernel,Kernel.map_apply _ e.measurable,Kernel.comap_apply,
      e.symm_apply_apply,Measure.map_map measurable_subtype_coe e.measurable]
    rfl

end MatrixBMDrift
