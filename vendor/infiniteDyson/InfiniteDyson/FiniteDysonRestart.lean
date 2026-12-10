module

public import InfiniteDyson.FiniteDysonGridLaw
public import InfiniteDyson.FiniteDysonSimpleLawUniqueness
public import InfiniteDyson.ConfigurationTightness
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Finite simple Dyson restart identities in the original filtration,
the finite-dimensional identity of Assiotis–Li arXiv:2609.26386v1,
Definition 6.8. The transition is the actual Gaussian Vandermonde kernel.
Repeated initial roots are not asserted to satisfy the strict-chamber premise. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped Topology NNReal ENNReal BigOperators Classical BoundedContinuousFunction
namespace InfiniteDyson

def strictChamberConfiguration {n : ℕ} (y : StrictY n) : Configuration :=
  Configuration.ofTuple y.val

theorem continuous_strictChamberConfiguration (n : ℕ) :
    Continuous (@strictChamberConfiguration n) :=
  (Configuration.continuous_ofTuple n).comp continuous_subtype_val

theorem strictChamberConfiguration_injective (n : ℕ) :
    Injective (@strictChamberConfiguration n) := by
  intro x y h
  apply Subtype.ext
  exact Configuration.ofTuple_inj_of_monotone x.property.monotone y.property.monotone h

theorem measurableEmbedding_strictChamberConfiguration (n : ℕ) :
    MeasurableEmbedding (@strictChamberConfiguration n) := by
  let : StandardBorelSpace (StrictY n) :=
    by
      let : PolishSpace (StrictY n) := (isOpen_strictChamber n).polishSpace
      infer_instance
  exact (continuous_strictChamberConfiguration n).measurable.measurableEmbedding
    (strictChamberConfiguration_injective n)

/-- The actual Gaussian transition acting on configuration tests. -/
def finiteDysonChamberTransition {n : ℕ} (t : Time) (φ : Configuration →ᵇ ℝ)
    (y : StrictY n) : ℝ :=
  ∫ z, φ (strictChamberConfiguration z) ∂gaussianDyson n t y

theorem measurable_finiteDysonChamberTransition {n : ℕ} (t : Time)
    (φ : Configuration →ᵇ ℝ) : Measurable (finiteDysonChamberTransition (n := n) t φ) := by
  have hm : Measurable (fun z : StrictY n => φ (strictChamberConfiguration z)) :=
    φ.continuous.measurable.comp (continuous_strictChamberConfiguration n).measurable
  exact hm.stronglyMeasurable.integral_kernel.measurable

theorem norm_finiteDysonChamberTransition_le {n : ℕ} (t : Time)
    (φ : Configuration →ᵇ ℝ) (y : StrictY n) :
    ‖finiteDysonChamberTransition t φ y‖ ≤ ‖φ‖ := by
  let : IsMarkovKernel (gaussianDyson n t) := isMarkovKernel_gaussianDyson n t
  have hh := norm_integral_le_of_norm_le_const (μ := gaussianDyson n t y)
    (Eventually.of_forall (fun z : StrictY n => φ.norm_coe_le_norm (strictChamberConfiguration z)))
  simpa [finiteDysonChamberTransition, Measure.real_def] using hh

/-- Measurable extension from the uniquely ordered finite simple sector.
Off that sector the extension is zero; every application below lies in it. -/
def finiteDysonConfigurationTransition (n : ℕ) (t : Time) (φ : Configuration →ᵇ ℝ) :
    Configuration → ℝ :=
  Function.extend (@strictChamberConfiguration n) (finiteDysonChamberTransition t φ) (fun _ => 0)

theorem measurable_finiteDysonConfigurationTransition (n : ℕ) (t : Time)
    (φ : Configuration →ᵇ ℝ) : Measurable (finiteDysonConfigurationTransition n t φ) :=
  (measurableEmbedding_strictChamberConfiguration n).measurable_extend
    (measurable_finiteDysonChamberTransition t φ) measurable_const

theorem finiteDysonConfigurationTransition_of_chamber {n : ℕ} (t : Time)
    (φ : Configuration →ᵇ ℝ) (y : StrictY n) :
    finiteDysonConfigurationTransition n t φ (strictChamberConfiguration y) =
      finiteDysonChamberTransition t φ y :=
  (strictChamberConfiguration_injective n).extend_apply _ _ _

theorem norm_finiteDysonConfigurationTransition_le (n : ℕ) (t : Time)
    (φ : Configuration →ᵇ ℝ) (η : Configuration) :
    ‖finiteDysonConfigurationTransition n t φ η‖ ≤ ‖φ‖ := by
  by_cases hη : ∃ y : StrictY n, strictChamberConfiguration y = η
  · obtain ⟨y, rfl⟩ := hη
    rw [finiteDysonConfigurationTransition_of_chamber]
    exact norm_finiteDysonChamberTransition_le t φ y
  · rw [finiteDysonConfigurationTransition, Function.extend_apply' _ _ _ hη, norm_zero]
    exact norm_nonneg _

/-- The checked past-event transition laws imply the bounded history-test
restart identity, without any independence between past and present states. -/
theorem HasGaussianDysonTransitions.integral_history_mul
    {Ω E : Type*} [m : MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    {s t : Time} (hst : s ≤ t) {H : Ω → E} (hH : Measurable[F s] H)
    {f : E → StrictY n} (hf : Measurable f) (hs : Y s =ᵐ[P] f ∘ H)
    (past : E →ᵇ ℝ) (future : StrictY n →ᵇ ℝ) :
    (∫ ω, past (H ω) * future (Y t ω) ∂P) =
      ∫ ω, past (H ω) * (∫ y, future y ∂gaussianDyson n (t-s) (Y s ω)) ∂P := by
  let K := (gaussianDyson n (t-s)).comap f hf
  let : IsMarkovKernel (gaussianDyson n (t-s)) := isMarkovKernel_gaussianDyson n (t-s)
  let : IsMarkovKernel K := inferInstance
  have hHm : Measurable H := hH.mono (F.le s) le_rfl
  have htm : Measurable (Y t) := (hY t).mono (F.le t) le_rfl
  have hpair := hK.map_history_pair hY hst hH hf hs
  let : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hHm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (P.map H ⊗ₘ K) := inferInstance
  let g : (E × StrictY n) →ᵇ ℝ :=
    past.compContinuous ⟨Prod.fst, continuous_fst⟩ *
      future.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hm : Measurable (fun h : E => past h * ∫ y, future y ∂K h) :=
    past.continuous.measurable.mul future.continuous.measurable.stronglyMeasurable.integral_kernel.measurable
  calc
    _ = ∫ p, g p ∂P.map (fun ω => (H ω, Y t ω)) :=
      (integral_map (hHm.prodMk htm).aemeasurable g.continuous.measurable.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂(P.map H ⊗ₘ K) := by rw [hpair]
    _ = ∫ h, ∫ y, past h * future y ∂K h ∂P.map H :=
      Measure.integral_compProd (g.integrable (μ := P.map H ⊗ₘ K))
    _ = ∫ h, past h * (∫ y, future y ∂K h) ∂P.map H := by simp_rw [integral_const_mul]
    _ = ∫ ω, past (H ω) * (∫ y, future y ∂K (H ω)) ∂P :=
      integral_map hHm.aemeasurable hm.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hs] with ω hω
      simp only [K, Kernel.comap_apply, hω, Function.comp_apply]

theorem HasGaussianDysonTransitions.map_eval_of_initial
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {n : ℕ} {Y : Time → Ω → StrictY n}
    (_hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (y : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = y) (t : Time) :
    P.map (Y t) = gaussianDyson n t y := by
  have hi : P.map (Y 0) = Measure.dirac y := by
    rw [Measure.map_congr h0, Measure.map_const, measure_univ, one_smul]
  have hh := hK 0 t zero_le univ MeasurableSet.univ
  simp only [Measure.restrict_univ, tsub_zero, hi] at hh
  rw [hh]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_dirac]

theorem HasGaussianDysonTransitions.integral_eval_of_initial
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (y : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = y) (t : Time) (φ : Configuration →ᵇ ℝ) :
    (∫ ω, φ (strictChamberConfiguration (Y t ω)) ∂P) = finiteDysonChamberTransition t φ y := by
  have hm : Measurable (fun z : StrictY n => φ (strictChamberConfiguration z)) :=
    φ.continuous.measurable.comp (continuous_strictChamberConfiguration n).measurable
  rw [← integral_map ((hY t).mono (F.le t) le_rfl).aemeasurable hm.aestronglyMeasurable,
    hK.map_eval_of_initial hY y h0 t]
  rfl

theorem SameLawOn.map_configuration_eval {S : Set ℝ} {P Q : ConfigurationLaw}
    (h : SameLawOn S P Q) {t : ℝ} (ht : t ∈ S) :
    P.map (fun x => x t) = Q.map (fun x => x t) := by
  let J : Finset ℝ := {t}
  let f : (J → Configuration) → Configuration := fun x => x ⟨t, by simp [J]⟩
  have hf : Measurable f := measurable_pi_apply _
  have hm : Measurable (fun x : ℝ → Configuration => fun j : J => x j.val) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)
  have hh := congrArg (Measure.map f) (h J (by simpa [J] using ht))
  unfold marginals at hh
  rw [Measure.map_map hf hm, Measure.map_map hf hm] at hh
  exact hh

/-- Definition 6.8's finite product identity for every chronological grid.
The last transition is the actual measurable configuration transition above. -/
theorem HasGaussianDysonTransitions.integral_configuration_grid_restart
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (m : ℕ) (times : Fin (m+2) → Time) (ht : StrictMono times)
    (tests : Fin (m+2) → Configuration →ᵇ ℝ) :
    let last : Fin (m+2) := Fin.last (m+1)
    let prev : Fin (m+2) := (Fin.last m).castSucc
    (∫ ω, ∏ i, tests i (strictChamberConfiguration (Y (times i) ω)) ∂P) =
      ∫ ω, (∏ i : Fin (m+1), tests i.castSucc
        (strictChamberConfiguration (Y (times i.castSucc) ω))) *
        finiteDysonConfigurationTransition n (times last-times prev) (tests last)
          (strictChamberConfiguration (Y (times prev) ω)) ∂P := by
  let last : Fin (m+2) := Fin.last (m+1)
  let prev : Fin (m+2) := (Fin.last m).castSucc
  let H : Ω → Fin (m+1) → StrictY n := fun ω i => Y (times i.castSucc) ω
  let past : (Fin (m+1) → StrictY n) →ᵇ ℝ := ∏ i : Fin (m+1),
    (tests i.castSucc).compContinuous ⟨fun y => strictChamberConfiguration (y i),
      (continuous_strictChamberConfiguration n).comp (continuous_apply i)⟩
  let future : StrictY n →ᵇ ℝ := (tests last).compContinuous
    ⟨strictChamberConfiguration, continuous_strictChamberConfiguration n⟩
  have hH : Measurable[F (times prev)] H := by
    let : MeasurableSpace Ω := F (times prev)
    apply measurable_pi_iff.mpr
    intro i
    exact (hY (times i.castSucc)).mono (F.mono (ht.monotone (by
      change i.val ≤ m
      exact Nat.le_of_lt_succ i.isLt))) le_rfl
  have hh := hK.integral_history_mul hY (ht.monotone (show prev ≤ last from Fin.le_last _))
    hH (measurable_pi_apply (Fin.last m)) (Eventually.of_forall (fun _ => rfl)) past future
  have hp (y : Fin (m+1) → StrictY n) : past y =
      ∏ i : Fin (m+1), tests i.castSucc (strictChamberConfiguration (y i)) := by simp [past]
  have hf (y : StrictY n) : future y = tests last (strictChamberConfiguration y) := rfl
  have hprod (ω : Ω) : (∏ i, tests i (strictChamberConfiguration (Y (times i) ω))) =
      (∏ i : Fin (m+1), tests i.castSucc (strictChamberConfiguration (Y (times i.castSucc) ω))) *
        tests last (strictChamberConfiguration (Y (times last) ω)) :=
    Fin.prod_univ_castSucc _
  simp_rw [hprod]
  simpa only [hp, hf, H, finiteDysonConfigurationTransition_of_chamber, finiteDysonChamberTransition]
    using hh

/-- The source's positive real-time grid, with the compensated elapsed time
identified exactly with the difference of its nonnegative-time representatives. -/
theorem HasGaussianDysonTransitions.integral_configuration_real_grid_restart
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (m : ℕ) (times : Fin (m+2) → ℝ) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (tests : Fin (m+2) → Configuration →ᵇ ℝ) :
    let last : Fin (m+2) := Fin.last (m+1)
    let prev : Fin (m+2) := (Fin.last m).castSucc
    (∫ ω, ∏ i, tests i (strictChamberConfiguration (Y (times i).toNNReal ω)) ∂P) =
      ∫ ω, (∏ i : Fin (m+1), tests i.castSucc
        (strictChamberConfiguration (Y (times i.castSucc).toNNReal ω))) *
        finiteDysonConfigurationTransition n (times last-times prev).toNNReal (tests last)
          (strictChamberConfiguration (Y (times prev).toNNReal ω)) ∂P := by
  let tr : Fin (m+2) → Time := fun i => (times i).toNNReal
  have htr : StrictMono tr := by
    intro i j hij
    change (times i).toNNReal < (times j).toNNReal
    exact (Real.toNNReal_lt_toNNReal_iff (hpos j)).mpr (ht hij)
  have hd : tr (Fin.last (m+1))-tr (Fin.last m).castSucc =
      (times (Fin.last (m+1))-times (Fin.last m).castSucc).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (htr.monotone (Fin.le_last _))]
    simp only [tr, Real.coe_toNNReal _ (hpos _).le]
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (ht.monotone (Fin.le_last _)))]
  have hh := hK.integral_configuration_grid_restart hY m tr htr tests
  dsimp only at hh ⊢
  rw [hd] at hh
  exact hh

theorem SameLawOn.integral_configuration_grid_real {S : Set ℝ} {P Q : ConfigurationLaw}
    (h : SameLawOn S P Q) {m : ℕ} (t : Fin m → ℝ) (ht : ∀ k, t k ∈ S)
    (G : (Fin m → Configuration) → ℝ) (hG : Measurable G) :
    (∫ x, G (fun k => x (t k)) ∂P) = ∫ x, G (fun k => x (t k)) ∂Q := by
  let J : Finset ℝ := Finset.univ.image t
  let e : Fin m → J := fun k => ⟨t k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
  let H : (J → Configuration) → ℝ := fun x => G (fun k => x (e k))
  have hH : Measurable H := hG.comp (measurable_pi_iff.mpr (fun k => measurable_pi_apply (e k)))
  have he := h J (by
    intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    exact ht k)
  have hr : Measurable (fun x : ℝ → Configuration => fun j : J => x j.val) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)
  have hP := integral_map (μ := P) hr.aemeasurable hH.aestronglyMeasurable
  have hQ := integral_map (μ := Q) hr.aemeasurable hH.aestronglyMeasurable
  change (∫ x, H x ∂marginals J P) = _ at hP
  change (∫ x, H x ∂marginals J Q) = _ at hQ
  exact hP.symm.trans ((congrArg (fun μ => ∫ x, H x ∂μ) he).trans hQ)

/-- The Markov FDD identity on the measurable configuration path law itself. -/
theorem HasGaussianDysonTransitions.integral_configuration_law_restart
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (m : ℕ) (times : Fin (m+2) → ℝ) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (tests : Fin (m+2) → Configuration →ᵇ ℝ) :
    let Q := P.map (fun ω => fun t : ℝ => strictChamberConfiguration (Y t.toNNReal ω))
    let last : Fin (m+2) := Fin.last (m+1)
    let prev : Fin (m+2) := (Fin.last m).castSucc
    (∫ x, ∏ i, tests i (x (times i)) ∂Q) =
      ∫ x, (∏ i : Fin (m+1), tests i.castSucc (x (times i.castSucc))) *
        finiteDysonConfigurationTransition n (times last-times prev).toNNReal (tests last)
          (x (times prev)) ∂Q := by
  have hm : Measurable (fun ω => fun t : ℝ => strictChamberConfiguration (Y t.toNNReal ω)) :=
    measurable_pi_iff.mpr (fun t => (continuous_strictChamberConfiguration n).measurable.comp
      ((hY t.toNNReal).mono (F.le t.toNNReal) le_rfl))
  have hleft : Measurable (fun x : ℝ → Configuration => ∏ i, tests i (x (times i))) := by fun_prop
  have hright : Measurable (fun x : ℝ → Configuration =>
      (∏ i : Fin (m+1), tests i.castSucc (x (times i.castSucc))) *
        finiteDysonConfigurationTransition n (times (Fin.last (m+1))-times (Fin.last m).castSucc).toNNReal
          (tests (Fin.last (m+1))) (x (times (Fin.last m).castSucc))) := by
    exact (Finset.measurable_prod _ (fun i _ => (tests i.castSucc).continuous.measurable.comp
      (measurable_pi_apply _))).mul
      ((measurable_finiteDysonConfigurationTransition _ _ _).comp (measurable_pi_apply _))
  dsimp only
  rw [integral_map hm.aemeasurable hleft.aestronglyMeasurable,
    integral_map hm.aemeasurable hright.aestronglyMeasurable]
  exact hK.integral_configuration_real_grid_restart hY m times ht hpos tests

/-- The same identity for the actual supplied finite SDE, written as literal
configuration tuples from its uniquely ordered active labels. -/
theorem FiniteDysonSolution.integral_configuration_grid_restart
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B X : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}
    (hX : FiniteDysonSolution P F B 2 I x X) (hB : BrownianFamily P F B) (e : Fin n ≃o I)
    (m : ℕ) (times : Fin (m+2) → Time) (ht : StrictMono times)
    (tests : Fin (m+2) → Configuration →ᵇ ℝ) :
    let last : Fin (m+2) := Fin.last (m+1)
    let prev : Fin (m+2) := (Fin.last m).castSucc
    (∫ ω, ∏ i, tests i (Configuration.ofTuple (fun j => X (e j) (times i) ω)) ∂P) =
      ∫ ω, (∏ i : Fin (m+1), tests i.castSucc
        (Configuration.ofTuple (fun j => X (e j) (times i.castSucc) ω))) *
        finiteDysonConfigurationTransition n (times last-times prev) (tests last)
          (Configuration.ofTuple (fun j => X (e j) (times prev) ω)) ∂P := by
  have hh := (hX.hasGaussianDysonTransitions hB e).integral_configuration_grid_restart
    (hX.adapted_finiteChamberProcess e) m times ht tests
  have hleft : (∫ ω, ∏ i, tests i
      (strictChamberConfiguration (finiteChamberProcess X e (times i) ω)) ∂P) =
      ∫ ω, ∏ i, tests i (Configuration.ofTuple (fun j => X (e j) (times i) ω)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hX.ae_finiteChamberProcess_val e] with ω hω
    simp only [strictChamberConfiguration, hω]
  have hright : (∫ ω, (∏ i : Fin (m+1), tests i.castSucc
      (strictChamberConfiguration (finiteChamberProcess X e (times i.castSucc) ω))) *
      finiteDysonConfigurationTransition n (times (Fin.last (m+1))-times (Fin.last m).castSucc)
        (tests (Fin.last (m+1)))
        (strictChamberConfiguration (finiteChamberProcess X e (times (Fin.last m).castSucc) ω)) ∂P) =
      ∫ ω, (∏ i : Fin (m+1), tests i.castSucc
        (Configuration.ofTuple (fun j => X (e j) (times i.castSucc) ω))) *
        finiteDysonConfigurationTransition n (times (Fin.last (m+1))-times (Fin.last m).castSucc)
          (tests (Fin.last (m+1)))
          (Configuration.ofTuple (fun j => X (e j) (times (Fin.last m).castSucc) ω)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hX.ae_finiteChamberProcess_val e] with ω hω
    simp only [strictChamberConfiguration, hω]
  exact hleft.symm.trans (hh.trans hright)




theorem FiniteDysonLaw.integral_eval_eq_chamberTransition {n : ℕ} (y : StrictY n)
    {P : ConfigurationLaw} (hP : FiniteDysonLaw (Configuration.ofTuple y.val) P)
    {t : ℝ} (ht : 0 < t) (φ : Configuration →ᵇ ℝ) :
    (∫ x, φ (x t) ∂P) = finiteDysonChamberTransition t.toNNReal φ y := by
  have hsimp : (Configuration.ofTuple y.val).Simple :=
    Configuration.simple_ofTuple_of_injective y.property.injective
  obtain ⟨_k, _hk, hs, _⟩ := hP.2.2
  obtain ⟨_, _, I, x, hx, hxm, μ, hμ, F, X, f, hB, hX, hf, hfc, hfp⟩ := hs hsimp
  let : IsProbabilityMeasure μ := hμ
  have hc := congrArg (fun ν : Measure ℝ => ν univ) hxm
  have hcard : I.card = n := by
    have hycard : (Configuration.ofTuple y.val).mass univ = (n : ℝ≥0∞) :=
      Configuration.hasCardinality_ofTuple y.val
    rw [hycard] at hc
    have hh : (I.card : ℝ≥0∞) = (n : ℝ≥0∞) := by
      simpa [countingMeasure, Measure.finsetSum_apply] using hc.symm
    exact_mod_cast hh
  let e : Fin n ≃o I := I.orderIsoOfFin hcard
  have hrow : (fun i => x (e i)) = y.val := by
    apply Configuration.ofTuple_inj_of_monotone
    · exact (show StrictMono (fun i => x (e i)) from
        fun i j hij => hx (e i).property (e j).property (e.strictMono hij)).monotone
    · exact y.property.monotone
    · apply Configuration.ext_mass
      exact (configuration_ofTuple_mass_of_orderIso e x).trans hxm.symm
  have hstate : strictDysonState (fun i => x (e i)) = y := by
    rw [hrow]
    apply Subtype.ext
    exact strictDysonState_val y.property
  have h0 := (hX.ae_finiteChamberProcess_initial hB e).mono fun ω hω => hω.trans hstate
  have htNN : ((t.toNNReal : Time) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have he := hfp.map_configuration_eval (show t ∈ Ici 0 from ht.le)
  rw [Measure.map_map (measurable_pi_apply t) hf] at he
  change μ.map (fun ω => f ω t) = P.map (fun x => x t) at he
  have hconf : (fun ω => f ω t) =ᵐ[μ]
      fun ω => strictChamberConfiguration (finiteChamberProcess X e t.toNNReal ω) := by
    filter_upwards [hfc, hX.ae_finiteChamberProcess_val e] with ω hc hv
    apply Configuration.ext_mass
    rw [← htNN, hc t.toNNReal]
    simp only [Real.toNNReal_coe]
    change _ = (Configuration.ofTuple (finiteChamberProcess X e t.toNNReal ω).val).mass
    rw [hv t.toNNReal]
    exact (configuration_ofTuple_mass_of_orderIso e (fun i => X i t.toNNReal ω)).symm
  calc
    _ = ∫ z, φ z ∂P.map (fun x => x t) :=
      (integral_map (measurable_pi_apply t).aemeasurable φ.continuous.measurable.aestronglyMeasurable).symm
    _ = ∫ z, φ z ∂μ.map (fun ω => f ω t) := by rw [← he]
    _ = ∫ ω, φ (f ω t) ∂μ := integral_map ((measurable_pi_apply t).comp hf).aemeasurable
      φ.continuous.measurable.aestronglyMeasurable
    _ = ∫ ω, φ (strictChamberConfiguration (finiteChamberProcess X e t.toNNReal ω)) ∂μ :=
      integral_congr_ae (hconf.mono (fun _ hω => congrArg φ hω))
    _ = _ := (hX.hasGaussianDysonTransitions hB e).integral_eval_of_initial
      (hX.adapted_finiteChamberProcess e) y h0 t.toNNReal φ




theorem FiniteDysonLaw.integral_configuration_grid_restart {n : ℕ} (y : StrictY n)
    {P : ConfigurationLaw} (hP : FiniteDysonLaw (Configuration.ofTuple y.val) P)
    (m : ℕ) (times : Fin (m+2) → ℝ) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (tests : Fin (m+2) → Configuration →ᵇ ℝ) :
    let last : Fin (m+2) := Fin.last (m+1)
    let prev : Fin (m+2) := (Fin.last m).castSucc
    (∫ x, ∏ i, tests i (x (times i)) ∂P) =
      ∫ x, (∏ i : Fin (m+1), tests i.castSucc (x (times i.castSucc))) *
        finiteDysonConfigurationTransition n (times last-times prev).toNNReal (tests last)
          (x (times prev)) ∂P := by
  have hsimp : (Configuration.ofTuple y.val).Simple :=
    Configuration.simple_ofTuple_of_injective y.property.injective
  obtain ⟨_k, _hk, hs, _⟩ := hP.2.2
  obtain ⟨_, _, I, x, hx, hxm, μ, hμ, F, X, f, hB, hX, hf, hfc, hfp⟩ := hs hsimp
  let : IsProbabilityMeasure μ := hμ
  have hc := congrArg (fun ν : Measure ℝ => ν univ) hxm
  have hcard : I.card = n := by
    have hycard : (Configuration.ofTuple y.val).mass univ = (n : ℝ≥0∞) :=
      Configuration.hasCardinality_ofTuple y.val
    rw [hycard] at hc
    have hh : (I.card : ℝ≥0∞) = (n : ℝ≥0∞) := by
      simpa [countingMeasure, Measure.finsetSum_apply] using hc.symm
    exact_mod_cast hh
  let e : Fin n ≃o I := I.orderIsoOfFin hcard
  let Y := finiteChamberProcess X e
  have hY := hX.adapted_finiteChamberProcess e
  have hK := hX.hasGaussianDysonTransitions hB e
  let Q : ConfigurationLaw := μ.map (fun ω => fun t : ℝ => strictChamberConfiguration (Y t.toNNReal ω))
  have hpath : Measurable (fun ω t => Y t ω) :=
    measurable_pi_iff.mpr (fun t => (hY t).mono (F.le t) le_rfl)
  have hCQ : ((μ.map (fun ω t => Y t ω)).map finiteChamberConfigurationPath) = Q := by
    rw [Measure.map_map (measurable_finiteChamberConfigurationPath n) hpath]
    rfl
  have hsame : SameLawOn (Ici 0) Q P := by
    have hh := hX.sameLawOn_finiteChamberConfigurationPath e f hf hfc
    change SameLawOn (Ici 0) (μ.map f) ((μ.map (fun ω t => Y t ω)).map finiteChamberConfigurationPath) at hh
    rw [hCQ] at hh
    exact fun J hJ => (hh J hJ).symm.trans (hfp J hJ)
  let G : (Fin (m+2) → Configuration) → ℝ := fun z => ∏ i, tests i (z i)
  let H : (Fin (m+2) → Configuration) → ℝ := fun z =>
    (∏ i : Fin (m+1), tests i.castSucc (z i.castSucc)) *
      finiteDysonConfigurationTransition n
        (times (Fin.last (m+1))-times (Fin.last m).castSucc).toNNReal
        (tests (Fin.last (m+1))) (z (Fin.last m).castSucc)
  have hG : Measurable G := by fun_prop
  have hH : Measurable H :=
    (Finset.measurable_prod _ (fun i _ => (tests i.castSucc).continuous.measurable.comp
      (measurable_pi_apply _))).mul
      ((measurable_finiteDysonConfigurationTransition _ _ _).comp (measurable_pi_apply _))
  have hleft := hsame.integral_configuration_grid_real times (fun i => (hpos i).le) G hG
  have hright := hsame.integral_configuration_grid_real times (fun i => (hpos i).le) H hH
  have hmiddle := hK.integral_configuration_law_restart hY m times ht hpos tests
  exact hleft.symm.trans (hmiddle.trans hright)

end InfiniteDyson
