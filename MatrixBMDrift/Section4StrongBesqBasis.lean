module

public import MatrixBMDrift.Section4SuppliedFiltration
public import MatrixBougerol.RelativeNullAugmentation

/-! The supplied initial array and original Brownian drivers on an
ambient-relative completed filtration, without changing the sample space. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open MatrixBougerol.RelativeNullAugmentation

namespace MatrixBMDrift

/-- The original array-driver filtration with all ambient measurable null
events adjoined at every time. -/
def section4StrongBesqBasis
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z) : Filtration Time mΩ :=
  relativeFiltration P (halfArrayDriverFiltration W Z hW hZ)

theorem section4StrongBesqBasis_raw_le
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z) :
    halfArrayDriverFiltration W Z hW hZ ≤ section4StrongBesqBasis P W Z hW hZ :=
  le_relativeFiltration P _

theorem section4StrongBesqBasis_initial
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z) :
    StronglyMeasurable[section4StrongBesqBasis P W Z hW hZ 0] Z := by
  have hRaw : Measurable[(halfArrayDriverFiltration W Z hW hZ) 0] Z :=
    Measurable.of_comap_le le_sup_right
  exact (hRaw.mono (section4StrongBesqBasis_raw_le P W Z hW hZ 0) le_rfl).stronglyMeasurable

theorem section4StrongBesqBasis_driver_adapted
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z) (j : Particle n) :
    StronglyAdapted (section4StrongBesqBasis P W Z hW hZ) (fun t ω => W t ω j.1 j.2) :=
  MatrixBougerol.RelativeNullAugmentation.stronglyAdapted_mono P _ _
    (halfArrayDriverFiltration_driver_adapted W Z hW hZ j)

/-- The Brownian path law is unchanged by the internal filtration choice. -/
theorem section4StrongBesqBasis_driver_isBrownian
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    (W : Time → Ω → HalfArray n)
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (j : Particle n) : IsBrownianReal (fun t ω => W t ω j.1 j.2) P := hB j

theorem section4StrongBesqBasis_increment_indep
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z)
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (j : Particle n) {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => W t ω j.1 j.2-W s ω j.1 j.2) inferInstance)
      (section4StrongBesqBasis P W Z hW hZ s) P :=
  indep_relativeCompletion_right P
    (halfArrayDriverFiltration_increment_indep W Z hW hZ hB hInd hFresh j hst)

/-- Ambient measurable null events already belong to the initial past.
No completeness assumption on the ambient probability is made. -/
theorem section4StrongBesqBasis_null_initial
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z)
    (N : Set Ω) (hN : MeasurableSet N) (hPN : P N = 0) :
    MeasurableSet[section4StrongBesqBasis P W Z hW hZ 0] N :=
  measurableSet_null P _ hN hPN

end MatrixBMDrift
