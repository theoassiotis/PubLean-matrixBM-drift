module

public import MatrixBMDrift.ConditionedRestart
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Trim

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift

/-- Finite-product Tonelli for a product whose factors depend on separate coordinates. -/
theorem lintegral_fin_product {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ y, ∏ i, f i (y i) ∂Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ y : E × (Fin n → E), f 0 y.1 * ∏ i : Fin n, f i.succ (y.2 i)
          ∂(μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ)) := by
        rw [(measurePreserving_piFinSuccAbove μ 0).symm.lintegral_map_equiv]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ]
      _ = (∫⁻ a, f 0 a ∂μ 0) * ∏ i : Fin n, ∫⁻ a, f i.succ a ∂μ i.succ := by
        rw [lintegral_prod_mul (μ := μ 0)
          (ν := Measure.pi (fun i : Fin n => μ i.succ))
          (g := fun y : Fin n → E => ∏ i : Fin n, f i.succ (y i))
          (hf 0).aemeasurable
          ((Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))).aemeasurable),
          ih _ _ (fun i : Fin n => hf i.succ)]
      _ = _ := by rw [Fin.prod_univ_succ]

/-- The actual product of finitely many Markov kernels. -/
noncomputable def finiteProductKernel {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {n : ℕ} (κ : Fin n → Kernel E F) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (Fin n → E) (Fin n → F) where
  toFun x := Measure.pi (fun i => κ i (x i))
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      ((κ i).measurable_coe (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)

@[simp] theorem finiteProductKernel_apply {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] {n : ℕ}
    (κ : Fin n → Kernel E F) [∀ i, IsMarkovKernel (κ i)] (x : Fin n → E) :
    finiteProductKernel κ x = Measure.pi (fun i => κ i (x i)) := rfl

instance finiteProductKernel_isMarkov {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] {n : ℕ}
    (κ : Fin n → Kernel E F) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (finiteProductKernel κ) := by
  constructor
  intro x
  change IsProbabilityMeasure (Measure.pi (fun i => κ i (x i)))
  infer_instance

/-- Product kernels act on product measures coordinate by coordinate. -/
theorem finiteProductKernel_comp_pi {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] {n : ℕ}
    (κ : Fin n → Kernel E F) [∀ i, IsMarkovKernel (κ i)]
    (μ : Fin n → Measure E) [∀ i, IsFiniteMeasure (μ i)] :
    finiteProductKernel κ ∘ₘ Measure.pi μ = Measure.pi (fun i => κ i ∘ₘ μ i) := by
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (finiteProductKernel κ).aemeasurable]
  simp_rw [finiteProductKernel_apply, Measure.pi_pi]
  rw [lintegral_fin_product μ (fun i x => κ i x (s i)) (fun i => (κ i).measurable_coe (hs i))]
  simp_rw [Measure.bind_apply (hs _) (κ _).aemeasurable]

theorem finiteProductKernel_comp {E F G : Type*}
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G] {n : ℕ}
    (κ : Fin n → Kernel E F) (η : Fin n → Kernel F G)
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] :
    finiteProductKernel (fun i => (η i).comp (κ i)) =
      (finiteProductKernel η).comp (finiteProductKernel κ) := by
  apply Kernel.ext
  intro x
  simpa only [Kernel.comp_apply, finiteProductKernel_apply] using
    (finiteProductKernel_comp_pi η (fun i => κ i (x i))).symm

theorem pi_dirac_eq {E : Type*} [MeasurableSpace E] {n : ℕ} (x : Fin n → E) :
    Measure.pi (fun i => Measure.dirac (x i)) = Measure.dirac x := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.dirac_apply' _ (hs _)]
  simp only [Set.indicator, Set.mem_univ_pi, Pi.one_apply, Fintype.prod_boole]
  split_ifs <;> rfl

theorem finiteProductKernel_id {E : Type*} [MeasurableSpace E] (n : ℕ) :
    finiteProductKernel (fun _ : Fin n => (Kernel.id : Kernel E E)) = Kernel.id := by
  apply Kernel.ext
  intro x
  simpa only [finiteProductKernel_apply, Kernel.id_apply] using pi_dirac_eq x

/-- Independent scalar semigroups define one row semigroup for every starting row. -/
noncomputable def independentSemigroup {n : ℕ} (Q : Fin n → MarkovSemigroup ℝ) :
    MarkovSemigroup (Row n) where
  kernel t := by
    let : ∀ i, IsMarkovKernel ((Q i).kernel t) := fun i => (Q i).isMarkov t
    exact finiteProductKernel (fun i => (Q i).kernel t)
  isMarkov t := by
    let : ∀ i, IsMarkovKernel ((Q i).kernel t) := fun i => (Q i).isMarkov t
    exact finiteProductKernel_isMarkov _
  zero := by
    simp only [show (fun i => (Q i).kernel 0) = (fun _ => Kernel.id) from
      funext (fun i => (Q i).zero)]
    exact finiteProductKernel_id n
  add s t := by
    let : ∀ i, IsMarkovKernel ((Q i).kernel s) := fun i => (Q i).isMarkov s
    let : ∀ i, IsMarkovKernel ((Q i).kernel t) := fun i => (Q i).isMarkov t
    simp only [show (fun i => (Q i).kernel (s + t)) =
      (fun i => ((Q i).kernel t).comp ((Q i).kernel s)) from funext (fun i => (Q i).add s t)]
    exact finiteProductKernel_comp _ _

def scalarObservation (t : Time) (w : RealPath) : ℝ := w.val t

theorem measurable_scalarObservation (t : Time) : Measurable (scalarObservation t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

theorem naturalPast_observe_eq_pi {n : ℕ} (s : Time) :
    naturalPast (observe (n := n)) s =
      @MeasurableSpace.pi (Fin n) (fun _ => RealPath)
        (fun _ => naturalPast scalarObservation s) := by
  simp only [naturalPast, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rw [iSup_comm]
  rfl

theorem productPathLaw_restrict_map_rectangle {n : ℕ}
    (μ : Fin n → Measure RealPath) [∀ i, IsFiniteMeasure (μ i)]
    (V : Fin n → Set RealPath) (u : Time) :
    ((Measure.pi μ).restrict (Set.univ.pi V)).map (observe u) =
      Measure.pi (fun i => ((μ i).restrict (V i)).map (scalarObservation u)) := by
  rw [Measure.restrict_pi_pi]
  exact Measure.pi_map_pi (fun _ => (measurable_scalarObservation u).aemeasurable)

/-- The full restricted row transition law on a product of scalar history events. -/
theorem productPathLaw_rectangle_transition {n : ℕ}
    (μ : Fin n → Measure RealPath) (Q : Fin n → MarkovSemigroup ℝ)
    (hμ : ∀ i, HasMarkovLaw (μ i) scalarObservation (Q i))
    (s t : Time) (V : Fin n → Set RealPath)
    (hV : ∀ i, MeasurableSet[naturalPast scalarObservation s] (V i)) :
    ((Measure.pi μ).restrict (Set.univ.pi V)).map (observe (s + t)) =
      (independentSemigroup Q).kernel t ∘ₘ
        ((Measure.pi μ).restrict (Set.univ.pi V)).map (observe s) := by
  let (i : Fin n) : IsProbabilityMeasure (μ i) := (hμ i).1
  let (i : Fin n) : IsMarkovKernel ((Q i).kernel t) := (Q i).isMarkov t
  change _ = finiteProductKernel (fun i => (Q i).kernel t) ∘ₘ _
  rw [productPathLaw_restrict_map_rectangle μ V (s + t),
    productPathLaw_restrict_map_rectangle μ V s, finiteProductKernel_comp_pi]
  congr 1
  funext i
  simpa only [add_tsub_cancel_left] using
    (hμ i).restrict_map_eq_bind (show s ≤ s + t from le_add_of_nonneg_right bot_le) (V i) (hV i)

/-- Independent scalar Markov path laws give the actual row Markov law in the
entire row observation history. The history extension is a finite-measure
pi-system argument, not an independence assumption about conditional laws. -/
theorem hasMarkovLaw_productPathLaw {n : ℕ}
    (μ : Fin n → Measure RealPath) (Q : Fin n → MarkovSemigroup ℝ)
    (hμ : ∀ i, HasMarkovLaw (μ i) scalarObservation (Q i)) :
    HasMarkovLaw (Measure.pi μ) observe (independentSemigroup Q) := by
  let (i : Fin n) : IsProbabilityMeasure (μ i) := (hμ i).1
  refine ⟨inferInstance, measurable_observe, ?_⟩
  intro s t A B hA hB
  let P := Measure.pi μ
  let g (w : EnsemblePath n) := (independentSemigroup Q).kernel t (observe s w) B
  have hg : Measurable g :=
    ((independentSemigroup Q).kernel t).measurable_coe hB |>.comp (measurable_observe s)
  let C : Set (Set (EnsemblePath n)) := Set.univ.pi '' Set.univ.pi
    (fun _ : Fin n => {V : Set RealPath | MeasurableSet[naturalPast scalarObservation s] V})
  have hle : naturalPast (observe (n := n)) s ≤
      (inferInstance : MeasurableSpace (EnsemblePath n)) := naturalPast_observe_le s
  have hgen : naturalPast (observe (n := n)) s = MeasurableSpace.generateFrom C := by
    rw [naturalPast_observe_eq_pi]
    let : MeasurableSpace RealPath := naturalPast scalarObservation s
    exact generateFrom_pi.symm
  have hpi : IsPiSystem C := by
    let : MeasurableSpace RealPath := naturalPast scalarObservation s
    exact isPiSystem_pi
  have hrect (V : Fin n → Set RealPath)
      (hV : ∀ i, MeasurableSet[naturalPast scalarObservation s] (V i)) :
      P ((Set.univ.pi V) ∩ observe (s + t) ⁻¹' B) = ∫⁻ w in Set.univ.pi V, g w ∂P := by
    have h := congrArg (fun ν : Measure (Row n) => ν B)
      (productPathLaw_rectangle_transition μ Q hμ s t V hV)
    rw [Measure.map_apply (measurable_observe (s + t)) hB,
      Measure.restrict_apply ((measurable_observe (s + t)) hB),
      Measure.bind_apply hB ((independentSemigroup Q).kernel t).aemeasurable,
      lintegral_map (((independentSemigroup Q).kernel t).measurable_coe hB)
        (measurable_observe s)] at h
    simpa only [Set.inter_comm] using h
  let L := (P.restrict (observe (s + t) ⁻¹' B)).trim hle
  let R := (P.withDensity g).trim hle
  have heq : L = R := by
    apply ext_of_generate_finite C hgen hpi
    · intro U hU
      have hmU : MeasurableSet[naturalPast (observe (n := n)) s] U :=
        hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hU
      obtain ⟨V, hV, rfl⟩ := hU
      have hmV : ∀ i, MeasurableSet[naturalPast scalarObservation s] (V i) :=
        fun i => hV i (Set.mem_univ i)
      change ((P.restrict (observe (s + t) ⁻¹' B)).trim hle) (Set.univ.pi V) =
        ((P.withDensity g).trim hle) (Set.univ.pi V)
      rw [trim_measurableSet_eq hle hmU, trim_measurableSet_eq hle hmU,
        Measure.restrict_apply (hle _ hmU), withDensity_apply g (hle _ hmU)]
      exact hrect V hmV
    · change ((P.restrict (observe (s + t) ⁻¹' B)).trim hle) Set.univ =
        ((P.withDensity g).trim hle) Set.univ
      rw [trim_measurableSet_eq hle MeasurableSet.univ,
        trim_measurableSet_eq hle MeasurableSet.univ,
        Measure.restrict_apply MeasurableSet.univ, withDensity_apply g MeasurableSet.univ]
      simpa only [Set.pi_univ, Set.univ_inter] using
        hrect (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  have h := congrArg (fun ν : @Measure (EnsemblePath n) (naturalPast observe s) => ν A) heq
  change ((P.restrict (observe (s + t) ⁻¹' B)).trim hle) A =
    ((P.withDensity g).trim hle) A at h
  rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA,
    Measure.restrict_apply (hle _ hA), withDensity_apply g (hle _ hA)] at h
  exact h

@[simp] theorem independentSemigroup_kernel {n : ℕ}
    (Q : Fin n → MarkovSemigroup ℝ) (t : Time) (x : Row n) :
    (independentSemigroup Q).kernel t x = Measure.pi (fun i => (Q i).kernel t (x i)) := rfl

 
theorem hasMarkovLaw_independentLaw {n : ℕ} {D : DiffusionFamily} {rate x : Row n}
    (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval) :
    HasMarkovLaw (independentLaw (fun i => D.paths (rate i)) x) observe
      (independentSemigroup (fun i => D.transitions (rate i))) := by
  exact hasMarkovLaw_productPathLaw _ _
    (fun i => ((hD.2 (rate i) (hr i)).2.2.2 (x i) (hx i)).2.1)

theorem independentLaw_ae_start {n : ℕ} {D : DiffusionFamily} {rate x : Row n}
    (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval) :
    ∀ᵐ w ∂independentLaw (fun i => D.paths (rate i)) x, observe 0 w = x := by
  let (i : Fin n) : IsProbabilityMeasure (D.paths (rate i) (x i)) :=
    (hD.2 (rate i) (hr i)).isProbabilityMeasure (hx i)
  have hi (i : Fin n) : ∀ᵐ w ∂independentLaw (fun i => D.paths (rate i)) x,
      observe 0 w i = x i := by
    have h := (measurePreserving_eval (fun i => D.paths (rate i) (x i)) i).quasiMeasurePreserving.ae
      ((hD.2 (rate i) (hr i)).2.2.2 (x i) (hx i)).1
    exact h.mono fun _ hw => hw.1
  filter_upwards [ae_all_iff.mpr hi] with w hw
  exact funext hw

theorem scalar_markovFDD_of_hasMarkovLaw (P : Measure RealPath) (Q : MarkovSemigroup ℝ)
    (hP : HasMarkovLaw P scalarObservation Q) {x : ℝ}
    (hstart : ∀ᵐ w ∂P, scalarObservation 0 w = x) :
    InterlacingDiffusions.HasMarkovFiniteDimensionalLaws P scalarObservation
      (Measure.dirac x) Q.transitionFamily := by
  let : IsProbabilityMeasure P := hP.1
  let F : Filtration Time (inferInstance : MeasurableSpace RealPath) :=
    ⟨naturalPast scalarObservation, by
      intro s t hst
      apply iSup_le
      intro u
      exact le_iSup_of_le ⟨u.val, u.property.trans hst⟩ le_rfl,
      naturalPast_le scalarObservation measurable_scalarObservation⟩
  have hi : P.map (scalarObservation 0) = Measure.dirac x := by
    rw [Measure.map_congr hstart, Measure.map_const, measure_univ, one_smul]
  apply InterlacingDiffusions.hasMarkovFiniteDimensionalLaws_of_earlier_event
    P _ Q.transitionFamily F scalarObservation
    (fun _ => measurable_naturalPast scalarObservation le_rfl) hi
  intro s t hst A hA
  exact hP.restrict_map_eq_bind hst A hA

/-- Measurability of a family of scalar continuous Markov path laws is derived
from its common transition family and measurable deterministic initial state. -/
theorem measurable_scalarPathLaw {A : Type*} [MeasurableSpace A]
    (laws : A → Measure RealPath) (initial : A → ℝ) (hInitial : Measurable initial)
    (Q : MarkovSemigroup ℝ) (hLaw : ∀ a, HasMarkovLaw (laws a) scalarObservation Q)
    (hstart : ∀ a, ∀ᵐ w ∂laws a, scalarObservation 0 w = initial a) : Measurable laws := by
  classical
  let (a : A) : IsProbabilityMeasure (laws a) := (hLaw a).1
  have hFDD (a : A) := scalar_markovFDD_of_hasMarkovLaw (laws a) Q (hLaw a) (hstart a)
  let ev (w : RealPath) (t : Time) := scalarObservation t w
  have hev : Measurable ev := Measurable.of_eval measurable_scalarObservation
  have hFinite (J : Finset Time) :
      Measurable (fun a => (laws a).map (fun w (i : J) => scalarObservation i.val w)) := by
    let p (w : RealPath) (i : J) := scalarObservation i.val w
    have hp : Measurable p := Measurable.of_eval fun i => measurable_scalarObservation i.val
    change Measurable (fun a => (laws a).map p)
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨U, hU, rfl⟩
    have hUm (i : J) : MeasurableSet (U i) := hU i (Set.mem_univ i)
    let V (r : Time) : Set ℝ := if hr : r ∈ J then U ⟨r, hr⟩ else Set.univ
    have hVm (r : Time) : MeasurableSet (V r) := by
      by_cases hr : r ∈ J
      · simpa only [V, dite_eq_left hr] using hUm ⟨r, hr⟩
      · simp only [V, dite_eq_right hr, MeasurableSet.univ]
    let ts := J.sort (· ≤ ·)
    let t := J.sup id
    have hts : ts.Pairwise (· ≤ ·) := J.pairwise_sort _
    have ht (r : Time) (hr : r ∈ ts) : r ≤ t :=
      Finset.le_sup (f := id) (by simpa only [ts, Finset.mem_sort] using hr)
    let R := InterlacingDiffusions.markovFiniteObservationKernel Q.transitionFamily
      (fun r => (V r).indicator (fun _ => (1 : ℝ≥0))) ts t
    have hEq (a : A) : (laws a).map p (Set.univ.pi U) = R (initial a) Set.univ := by
      have hpre : p ⁻¹' (Set.univ.pi U) =
          InterlacingDiffusions.markovCylinder scalarObservation ts V := by
        ext w
        simp only [Set.mem_preimage, Set.mem_univ_pi, p, InterlacingDiffusions.markovCylinder,
          Set.mem_ofPred_eq]
        constructor
        · intro h r hr
          have hr' : r ∈ J := by simpa only [ts, Finset.mem_sort] using hr
          simpa only [V, dite_eq_left hr'] using h ⟨r, hr'⟩
        · intro h i
          have hi := h i.val (by simpa only [ts, Finset.mem_sort] using i.property)
          simpa only [V, dite_eq_left i.property] using hi
      rw [Measure.map_apply hp (MeasurableSet.univ_pi hUm), hpre]
      have hmass := congrArg (fun ν : Measure ℝ => ν Set.univ) (hFDD a ts hts t ht V hVm)
      rw [Measure.map_apply (measurable_scalarObservation t) MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ,
        Measure.dirac_bind R.measurable (initial a)] at hmass
      exact hmass
    simp_rw [hEq]
    exact (R.measurable_coe MeasurableSet.univ).comp hInitial
  have hPath : Measurable (fun a => (laws a).map ev) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_measurableCylinders (α := fun _ : Time => ℝ)).symm
      isPiSystem_measurableCylinders
    intro B hB
    obtain ⟨J, V, hV, rfl⟩ := (mem_measurableCylinders B).mp hB
    have he (a : A) : (laws a).map ev (cylinder J V) =
        (laws a).map (fun w (i : J) => scalarObservation i.val w) V := by
      rw [Measure.map_apply hev hV.cylinder,
        Measure.map_apply (Measurable.of_eval fun i => measurable_scalarObservation i.val) hV]
      rfl
    simp_rw [he]
    exact (Measure.measurable_coe hV).comp (hFinite J)
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have hB' : MeasurableSet[MeasurableSpace.comap ev inferInstance] B := hB
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB'
  simp_rw [← Measure.map_apply hev hU]
  exact (Measure.measurable_coe hU).comp hPath



noncomputable def DiffusionFamily.interiorPathKernel (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) : Kernel D.interval RealPath where
  toFun x := D.paths rate x.val
  measurable' := measurable_scalarPathLaw _ Subtype.val measurable_subtype_coe (D.transitions rate)
    (fun x => (hD.2.2.2 x.val x.property).2.1)
    (fun x => (hD.2.2.2 x.val x.property).1.mono fun _ hw => hw.1)

instance DiffusionFamily.interiorPathKernel_isMarkov (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) : IsMarkovKernel (D.interiorPathKernel rate hD) :=
  ⟨fun x => hD.isProbabilityMeasure x.property⟩

/-- A semigroup preserving a measurable set may be made absorbing outside it. -/
noncomputable def absorbOutsideSemigroup {E : Type*} [MeasurableSpace E]
    (Q : MarkovSemigroup E) (I : Set E) (hI : MeasurableSet I)
    (hsupport : ∀ t x, x ∈ I → ∀ᵐ y ∂Q.kernel t x, y ∈ I) : MarkovSemigroup E where
  kernel t := by
    classical
    exact Kernel.piecewise hI (Q.kernel t) Kernel.id
  isMarkov t := by
    classical
    let := Q.isMarkov t
    infer_instance
  zero := by
    classical
    rw [Q.zero]
    ext x
    simp only [Kernel.piecewise_apply, ite_self]
  add s t := by
    classical
    apply Kernel.ext
    intro x
    by_cases hx : x ∈ I
    · simp only [Kernel.piecewise_apply, hx, ite_true, Kernel.comp_apply]
      rw [Q.add, Kernel.comp_apply]
      apply Eq.symm
      apply Measure.bind_congr_right
      filter_upwards [hsupport s x hx] with y hy
      simp only [Kernel.piecewise_apply, hy, ite_true]
    · simp only [Kernel.piecewise_apply, hx, ite_false, Kernel.comp_apply, Kernel.id_apply,
        Measure.dirac_bind (Kernel.measurable _)]

theorem DiffusionFamily.IsAdmissibleAt.transitions_ae_interval {D : DiffusionFamily}
    {rate : ℝ} (hD : D.IsAdmissibleAt rate) {x : ℝ} (hx : x ∈ D.interval) (t : Time) :
    ∀ᵐ y ∂(D.transitions rate).kernel t x, y ∈ D.interval := by
  have hP := (hD.2.2.2 x hx).2.1
  have hs : ∀ᵐ w ∂D.paths rate x, scalarObservation 0 w = x :=
    (hD.2.2.2 x hx).1.mono fun _ hw => hw.1
  rw [← hP.map_eq_kernel hs t]
  exact (ae_map_iff (measurable_scalarObservation t).aemeasurable D.isOpen_interval.measurableSet).mpr
    ((hD.2.2.2 x hx).1.mono fun _ hw => hw.2 t)

noncomputable def DiffusionFamily.absorbedSemigroup (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) : MarkovSemigroup ℝ :=
  absorbOutsideSemigroup (D.transitions rate) D.interval D.isOpen_interval.measurableSet
    (fun t _ hx => hD.transitions_ae_interval hx t)

theorem DiffusionFamily.IsAdmissibleAt.hasMarkovLaw_absorbed {D : DiffusionFamily}
    {rate : ℝ} (hD : D.IsAdmissibleAt rate) {x : ℝ} (hx : x ∈ D.interval) :
    HasMarkovLaw (D.paths rate x) scalarObservation (D.absorbedSemigroup rate hD) := by
  classical
  have hP : HasMarkovLaw (D.paths rate x) scalarObservation (D.transitions rate) :=
    (hD.2.2.2 x hx).2.1
  refine ⟨hP.1, hP.2.1, ?_⟩
  intro s t A B hA hB
  rw [hP.2.2 s t A B hA hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (hD.2.2.2 x hx).1] with w hw
  simp only [DiffusionFamily.absorbedSemigroup, absorbOutsideSemigroup,
    Kernel.piecewise_apply, scalarObservation, hw.2 s, ite_true]

def constantRealPath (x : ℝ) : RealPath := ⟨fun _ => x, continuous_const⟩

theorem measurable_constantRealPath : Measurable constantRealPath := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun _ => measurable_id

theorem hasMarkovLaw_constantRealPath_absorbed {D : DiffusionFamily} {rate : ℝ}
    (hD : D.IsAdmissibleAt rate) {x : ℝ} (hx : x ∉ D.interval) :
    HasMarkovLaw (Measure.dirac (constantRealPath x)) scalarObservation
      (D.absorbedSemigroup rate hD) := by
  classical
  refine ⟨inferInstance, measurable_scalarObservation, ?_⟩
  intro s t A B hA hB
  have hmA : MeasurableSet A := naturalPast_le scalarObservation measurable_scalarObservation s A hA
  have hg : Measurable (fun w => (D.absorbedSemigroup rate hD).kernel t (scalarObservation s w) B) :=
    ((D.absorbedSemigroup rate hD).kernel t).measurable_coe hB |>.comp (measurable_scalarObservation s)
  rw [Measure.dirac_apply' _ (hmA.inter ((measurable_scalarObservation (s + t)) hB)),
    setLIntegral_dirac' hg hmA]
  simp only [scalarObservation, constantRealPath, DiffusionFamily.absorbedSemigroup,
    absorbOutsideSemigroup, Kernel.piecewise_apply, hx, ite_false, Kernel.id_apply,
    Measure.dirac_apply' _ hB]
  by_cases hb : x ∈ B <;> simp [Set.indicator, hb, scalarObservation]

noncomputable def retractToInterval (I : Set ℝ) (z : I) (x : ℝ) : I := by
  classical
  exact if hx : x ∈ I then ⟨x, hx⟩ else z

theorem measurable_retractToInterval {I : Set ℝ} (hI : MeasurableSet I) (z : I) :
    Measurable (retractToInterval I z) := by
  classical
  apply Measurable.subtype_mk
  have heq : (fun x => (retractToInterval I z x).val) = I.piecewise id (fun _ => z.val) := by
    funext x
    by_cases hx : x ∈ I <;> simp [retractToInterval, Set.piecewise, hx]
  exact heq.symm ▸ measurable_id.piecewise hI measurable_const

@[simp] theorem retractToInterval_of_mem {I : Set ℝ} (z : I) {x : ℝ} (hx : x ∈ I) :
    retractToInterval I z x = ⟨x, hx⟩ := by
  classical
  simp only [retractToInterval, dite_eq_left hx]

/-- Extend the actual interior scalar path laws by stationary paths outside the interval. -/
noncomputable def DiffusionFamily.extendedPathKernel (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) (z : D.interval) : Kernel ℝ RealPath := by
  classical
  exact Kernel.piecewise D.isOpen_interval.measurableSet
    ((D.interiorPathKernel rate hD).comap (retractToInterval D.interval z)
      (measurable_retractToInterval D.isOpen_interval.measurableSet z))
    (Kernel.deterministic constantRealPath measurable_constantRealPath)

instance DiffusionFamily.extendedPathKernel_isMarkov (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) (z : D.interval) :
    IsMarkovKernel (D.extendedPathKernel rate hD z) := by
  classical
  unfold DiffusionFamily.extendedPathKernel
  infer_instance

theorem DiffusionFamily.extendedPathKernel_apply_of_mem (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) (z : D.interval) {x : ℝ} (hx : x ∈ D.interval) :
    D.extendedPathKernel rate hD z x = D.paths rate x := by
  classical
  simp only [DiffusionFamily.extendedPathKernel, Kernel.piecewise_apply, hx, ite_true,
    Kernel.comap_apply, retractToInterval_of_mem z hx]
  rfl

theorem DiffusionFamily.extendedPathKernel_apply_of_not_mem (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) (z : D.interval) {x : ℝ} (hx : x ∉ D.interval) :
    D.extendedPathKernel rate hD z x = Measure.dirac (constantRealPath x) := by
  classical
  simp only [DiffusionFamily.extendedPathKernel, Kernel.piecewise_apply, hx, ite_false,
    Kernel.deterministic_apply]

theorem DiffusionFamily.extendedPathKernel_hasMarkovLaw (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) (z : D.interval) (x : ℝ) :
    HasMarkovLaw (D.extendedPathKernel rate hD z x) scalarObservation
      (D.absorbedSemigroup rate hD) := by
  by_cases hx : x ∈ D.interval
  · rw [D.extendedPathKernel_apply_of_mem rate hD z hx]
    exact hD.hasMarkovLaw_absorbed hx
  · rw [D.extendedPathKernel_apply_of_not_mem rate hD z hx]
    exact hasMarkovLaw_constantRealPath_absorbed hD hx

theorem DiffusionFamily.extendedPathKernel_ae_start (D : DiffusionFamily) (rate : ℝ)
    (hD : D.IsAdmissibleAt rate) (z : D.interval) (x : ℝ) :
    ∀ᵐ w ∂D.extendedPathKernel rate hD z x, scalarObservation 0 w = x := by
  by_cases hx : x ∈ D.interval
  · rw [D.extendedPathKernel_apply_of_mem rate hD z hx]
    exact (hD.2.2.2 x hx).1.mono fun _ hw => hw.1
  · rw [D.extendedPathKernel_apply_of_not_mem rate hD z hx]
    exact (ae_dirac_iff (measurableSet_eq_fun (measurable_scalarObservation 0)
      (measurable_const : Measurable (fun (_ : RealPath) => x)))).mpr rfl



noncomputable def independentPathKernel {n : ℕ} (D : DiffusionFamily) (hD : D.IsAdmissible)
    (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval) :
    Kernel (Row n) (EnsemblePath n) :=
  finiteProductKernel (fun i => D.extendedPathKernel (rate i) (hD.2 (rate i) (hr i)) z)

instance independentPathKernel_isMarkov {n : ℕ} (D : DiffusionFamily) (hD : D.IsAdmissible)
    (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval) :
    IsMarkovKernel (independentPathKernel D hD rate hr z) := by
  unfold independentPathKernel
  infer_instance

theorem independentPathKernel_apply_of_interior {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval)
    {x : Row n} (hx : ∀ i, x i ∈ D.interval) :
    independentPathKernel D hD rate hr z x = independentLaw (fun i => D.paths (rate i)) x := by
  change Measure.pi (fun i => D.extendedPathKernel (rate i) (hD.2 (rate i) (hr i)) z (x i)) = _
  unfold independentLaw
  congr 1
  funext i
  exact D.extendedPathKernel_apply_of_mem (rate i) (hD.2 (rate i) (hr i)) z (hx i)

theorem independentPathKernel_hasMarkovLaw {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval) (x : Row n) :
    HasMarkovLaw (independentPathKernel D hD rate hr z x) observe
      (independentSemigroup (fun i => D.absorbedSemigroup (rate i) (hD.2 (rate i) (hr i)))) :=
  hasMarkovLaw_productPathLaw _ _
    (fun i => D.extendedPathKernel_hasMarkovLaw (rate i) (hD.2 (rate i) (hr i)) z (x i))

theorem independentPathKernel_ae_start {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval) (x : Row n) :
    ∀ᵐ w ∂independentPathKernel D hD rate hr z x, observe 0 w = x := by
  let μ (i : Fin n) := D.extendedPathKernel (rate i) (hD.2 (rate i) (hr i)) z (x i)
  let (i : Fin n) : IsProbabilityMeasure (μ i) := inferInstance
  change ∀ᵐ w ∂Measure.pi μ, observe 0 w = x
  have hi (i : Fin n) : ∀ᵐ w ∂Measure.pi μ, observe 0 w i = x i :=
    (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (D.extendedPathKernel_ae_start (rate i) (hD.2 (rate i) (hr i)) z (x i))
  filter_upwards [ae_all_iff.mpr hi] with w hw
  exact funext hw

theorem independentPathKernel_hasRestart {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval) (x : Row n) :
    HasDeterministicPathRestart (independentPathKernel D hD rate hr z x)
      (independentPathKernel D hD rate hr z) :=
  hasDeterministicPathRestart_of_common_markovLaw _ _ _
    (independentPathKernel_hasMarkovLaw D hD rate hr z x)
    (independentPathKernel_hasMarkovLaw D hD rate hr z)
    (independentPathKernel_ae_start D hD rate hr z)

/-- The actual independent diffusion family therefore has a single conditioned
row semigroup. The only remaining condition at a starting row is positivity of
its actual eternal-survival probability. -/
noncomputable def conditionedIndependentSemigroup {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval) :
    MarkovSemigroup (Row n) :=
  conditionedRestartSemigroup (independentPathKernel D hD rate hr z) D.isOpen_interval
    (independentPathKernel_hasRestart D hD rate hr z)
    (independentPathKernel_ae_start D hD rate hr z)

theorem hasMarkovLaw_conditionedIndependent {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval)
    {x : Row n} (hx : ∀ i, x i ∈ D.interval)
    (hpos : independentLaw (fun i => D.paths (rate i)) x (noCollision D.interval) ≠ 0) :
    HasMarkovLaw (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
      (noCollision D.interval)) observe (conditionedIndependentSemigroup D hD rate hr z) := by
  have hk := independentPathKernel_apply_of_interior D hD rate hr z hx
  have hpk : survivalProbability (independentPathKernel D hD rate hr z) D.interval x ≠ 0 := by
    simpa only [survivalProbability, hk] using hpos
  have h := hasMarkovLaw_conditionedRestart (independentPathKernel D hD rate hr z)
    D.isOpen_interval (independentPathKernel_hasRestart D hD rate hr z)
    (independentPathKernel_ae_start D hD rate hr z) x hpk
  simpa only [hk, conditionedIndependentSemigroup] using h

theorem conditionedIndependentSemigroup_kernel {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (z : D.interval)
    (t : Time) {x : Row n} (hx : ∀ i, x i ∈ D.interval)
    (hpos : independentLaw (fun i => D.paths (rate i)) x (noCollision D.interval) ≠ 0) :
    (conditionedIndependentSemigroup D hD rate hr z).kernel t x =
      (((independentLaw (fun i => D.paths (rate i)) x).restrict
        (chamberSurvival D.interval t)).map (observe t)).withDensity
          (fun y => survivalProbability (independentPathKernel D hD rate hr z) D.interval y /
            independentLaw (fun i => D.paths (rate i)) x (noCollision D.interval)) := by
  have hk := independentPathKernel_apply_of_interior D hD rate hr z hx
  have hpk : survivalProbability (independentPathKernel D hD rate hr z) D.interval x ≠ 0 := by
    simpa only [survivalProbability, hk] using hpos
  have h := conditionedRestartSemigroup_kernel_of_ne_zero (independentPathKernel D hD rate hr z)
    D.isOpen_interval (independentPathKernel_hasRestart D hD rate hr z)
    (independentPathKernel_ae_start D hD rate hr z) t hpk
  simpa only [conditionedIndependentSemigroup, chamberKilledKernel_apply _ D.isOpen_interval,
    survivalProbability, hk] using h

theorem exists_conditionedIndependentSemigroup {n : ℕ} (D : DiffusionFamily)
    (hD : D.IsAdmissible) (rate : Row n) (hr : ∀ i, 0 ≤ rate i) :
    ∃ Q : MarkovSemigroup (Row n), ∀ x ∈ orderedIn D.interval n,
      independentLaw (fun i => D.paths (rate i)) x (noCollision D.interval) ≠ 0 →
      HasMarkovLaw (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
        (noCollision D.interval)) observe Q := by
  obtain ⟨a, ha⟩ := hD.1.1
  let z : D.interval := ⟨a, ha⟩
  exact ⟨conditionedIndependentSemigroup D hD rate hr z,
    fun _ hx hp => hasMarkovLaw_conditionedIndependent D hD rate hr z hx.1 hp⟩

end MatrixBMDrift
