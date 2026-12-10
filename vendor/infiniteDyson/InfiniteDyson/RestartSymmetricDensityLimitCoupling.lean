module

public import InfiniteDyson.RestartSymmetricDensityMeans

/-! Actual one-time vague copies for the moment passage in Remark 6.12. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace InfiniteDyson
noncomputable section

/-- The original closed-truncation laws admit one common one-time vague
coupling along a subsequence, whose limiting copy has no deterministic atoms. -/
theorem RestartClosedFamily.exists_oneTime_vague_coupling
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω)
      (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ (Zn : ℕ → Ω → Configuration) (Z : Ω → Configuration),
        (∀ n, HasLaw (Zn n) ((F.law (ns n)).map (fun x => x t)) μ) ∧
        HasLaw Z ((Xi.withInitial b v).map (fun x => x t)) μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n => Zn n ω) atTop (𝓝 (Z ω))) ∧
        (∀ a : ℝ, ∀ᵐ ω ∂μ, (Z ω).mass {a} = 0) := by
  let P := Xi.withInitial b v
  letI : IsProbabilityMeasure P := (F.determinantal_laws hXi hv none).1
  letI (n : ℕ) : IsProbabilityMeasure (F.law n) := (F.determinantal n).1
  obtain ⟨ns, hns, Y, hYm, hY, hZ, hconv⟩ :=
    (F.marginalsConverge hXi hv).exists_subsequence_coupled_grid
      (T := Unit) (fun _ => t) (fun _ => ht)
  let μ := (P.map (fun x (_ : Unit) => x t)).prod (volume : Measure unitInterval)
  have hcoord (Q : ConfigurationLaw) : HasLaw (fun y : Unit → Configuration => y ())
      (Q.map (fun x => x t)) (Q.map (fun x (_ : Unit) => x t)) := by
    refine ⟨(measurable_pi_apply ()).aemeasurable, ?_⟩
    rw [Measure.map_map (measurable_pi_apply () : Measurable (fun y : Unit → Configuration => y ()))
      (measurable_pi_iff.mpr fun _ : Unit =>
        (measurable_pi_apply t : Measurable (fun x : ℝ → Configuration => x t)))]
    rfl
  have hlimit : HasLaw (fun z : (Unit → Configuration) × unitInterval => z.1 ())
      (P.map (fun x => x t)) μ := (hcoord P).fun_comp hZ
  refine ⟨ns, hns, (Unit → Configuration) × unitInterval, inferInstance, μ,
    inferInstance, (fun n z => Y n z ()), (fun z => z.1 ()), ?_, hlimit, ?_, ?_⟩
  · exact fun n => (hcoord (F.law (ns n))).fun_comp (hY n)
  · exact hconv.mono fun z hz => (continuous_apply ()).continuousAt.tendsto.comp hz
  · intro a
    have hm : MeasurableSet {ζ : Configuration | ζ.mass {a} = 0} :=
      measurableSet_eq_fun (measurable_configuration_mass_apply (measurableSet_singleton a))
        measurable_const
    apply (hlimit.ae_iff (measurableSet_setOfPred.mp hm)).mpr
    have hno := (F.determinantal_laws hXi hv none).ae_no_fixed_atom ht a
    exact (ae_map_iff (measurable_pi_apply t).aemeasurable hm).mpr hno

end
end InfiniteDyson
