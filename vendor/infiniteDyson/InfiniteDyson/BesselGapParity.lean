module

public import InfiniteDyson.BesselGapFunctional
public import InfiniteDyson.BesselNormalizedDriver
public import InfiniteDyson.ScalarWienerLaw
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Independence.Process.Basic

/-! The parity independence and common law of the actual Bessel prefix controls
in Assiotis–Li, arXiv:2609.26386v1, Lemma 8.17. All path functionals below
are common Borel functions of disjoint adjacent Brownian path pairs. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace InfiniteDyson
noncomputable section

/-- Disjoint groups of independent sigma-algebras are mutually independent.
This finite-intersection proof avoids any countability restriction on the groups. -/
theorem iIndep_disjoint_groups {Ω ι κ : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ι → MeasurableSpace Ω}
    (hM : ∀ i, M i ≤ m) (hI : iIndep M P) (S : κ → Set ι)
    (hS : ∀ k l, k ≠ l → Disjoint (S k) (S l)) : iIndep (fun k => ⨆ i ∈ S k, M i) P := by
  classical
  rw [iIndep_iff]
  intro s A hA
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hks ih =>
    have hdis : Disjoint (S k) (⋃ j ∈ (s : Set κ), S j) := by
      apply Set.disjoint_iUnion_right.mpr
      intro j
      apply Set.disjoint_iUnion_right.mpr
      intro hj
      exact hS k j (by intro he; exact hks (he ▸ hj))
    have hind := indep_iSup_of_disjoint hM hI hdis
    have hright : (⨆ j ∈ (s : Set κ), ⨆ i ∈ S j, M i) ≤
        ⨆ i ∈ ⋃ j ∈ (s : Set κ), S j, M i := by
      refine iSup₂_le fun j hj => iSup₂_le fun i hi => ?_
      exact le_iSup₂_of_le i (by simp only [mem_iUnion]; exact ⟨j, hj, hi⟩) le_rfl
    have hind' := indep_of_indep_of_le_right hind hright
    have hleft : MeasurableSet[⨆ i ∈ S k, M i] (A k) := hA k (Finset.mem_insert_self _ _)
    have hrightA : MeasurableSet[⨆ j ∈ (s : Set κ), ⨆ i ∈ S j, M i] (⋂ j ∈ s, A j) := by
      apply MeasurableSet.biInter s.countable_toSet
      intro j hj
      have hle : (⨆ i ∈ S j, M i) ≤ (⨆ j ∈ (s : Set κ), ⨆ i ∈ S j, M i) :=
        le_iSup_of_le j (le_iSup_of_le hj le_rfl)
      exact (MeasurableSpace.le_def.mp hle) _ (hA j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biInter_insert, Finset.prod_insert hks,
      (Indep_iff _ _ P).mp hind' _ _ hleft hrightA, ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))]

/-- The Borel sigma-algebra of continuous paths is exactly the one generated
by all evaluations. Independence of their underlying processes therefore
is independence as continuous-path-valued random variables. -/
theorem iIndepFun_continuousMap_iff {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → C(Time, ℝ)} :
    iIndepFun X P ↔ iIndepFun (fun i ω t => X i ω t) P := by
  change iIndep (fun i => MeasurableSpace.comap (X i) inferInstance) P ↔
    iIndep (fun i => MeasurableSpace.comap (fun ω t => X i ω t) inferInstance) P
  have heq : (fun i => MeasurableSpace.comap (X i) inferInstance) =
      (fun i => MeasurableSpace.comap (fun ω t => X i ω t) inferInstance) := by
    funext i
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  rw [heq]

/-- The same evaluation-generated sigma-algebra transfers equality of raw
process laws back to continuous-path laws. The continuous-path subset need
not be measurable in the uncountable product space. -/
theorem identDistrib_continuousMap_of_eval {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → C(Time, ℝ)} {Y : Ω' → C(Time, ℝ)}
    (hX : Measurable X) (hY : Measurable Y)
    (h : IdentDistrib (fun ω t => X ω t) (fun ω t => Y ω t) P P') :
    IdentDistrib X Y P P' := by
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  apply Measure.ext
  intro s hs
  have hcoe : (inferInstance : MeasurableSpace C(Time, ℝ)) =
      MeasurableSpace.comap (fun f : C(Time, ℝ) => (f : Time → ℝ)) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  rw [Measure.map_apply hX hs, Measure.map_apply hY hs]
  change @MeasurableSet _ (inferInstance : MeasurableSpace C(Time, ℝ)) s at hs
  rw [hcoe] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  exact h.measure_mem_eq hu

/-- Continuous-path versions of standard Brownian motions have the same law. -/
theorem identDistrib_brownian_continuousMap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → C(Time, ℝ)} (hX : Measurable X) (hY : Measurable Y)
    (hBX : IsBrownianReal (fun t ω => X ω t) P)
    (hBY : IsBrownianReal (fun t ω => Y ω t) P) : IdentDistrib X Y P P := by
  apply identDistrib_continuousMap_of_eval hX hY
  apply (identDistrib_iff_forall_finset_identDistrib
    (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp hX).aemeasurable
    (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp hY).aemeasurable).mpr
  intro I
  exact (hBX.hasLaw I).identDistrib (hBY.hasLaw I)

/-- Pairwise disjoint measurable coordinate blocks give mutually independent
block-valued functions. -/
theorem iIndepFun_disjoint_pair {Ω ι κ E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → E} (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X P)
    (a b : κ → ι) (hdis : ∀ k l, k ≠ l →
      a k ≠ a l ∧ a k ≠ b l ∧ b k ≠ a l ∧ b k ≠ b l) :
    iIndepFun (fun k ω => (X (a k) ω, X (b k) ω)) P := by
  classical
  let S : κ → Set ι := fun k => {a k, b k}
  have hS : ∀ k l, k ≠ l → Disjoint (S k) (S l) := by
    intro k l hkl
    obtain ⟨haa, hab, hba, hbb⟩ := hdis k l hkl
    apply Set.disjoint_left.mpr
    intro i hi hj
    simp only [S, mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with hj | hj <;> contradiction
  have hg := iIndep_disjoint_groups (fun i => (hX i).comap_le) hI.iIndep S hS
  apply iIndep_of_iIndep_of_le hg
  intro k
  have hm : @Measurable Ω (E × E) (⨆ i ∈ S k, MeasurableSpace.comap (X i) inferInstance)
      inferInstance (fun ω => (X (a k) ω, X (b k) ω)) := by
    apply Measurable.prodMk
    · apply Measurable.of_comap_le
      exact le_iSup_of_le (a k) (le_iSup_of_le (show a k ∈ S k from Or.inl rfl) le_rfl)
    · apply Measurable.of_comap_le
      exact le_iSup_of_le (b k) (le_iSup_of_le (show b k ∈ S k from Or.inr (Set.mem_singleton _)) le_rfl)
  exact hm.comap_le

/-- Actual normalized adjacent Brownian drivers, as measurable continuous
path-valued random variables. Each parity class uses disjoint original
coordinate pairs, and every label has the same continuous-path law. -/
theorem BrownianFamily.exists_normalized_gap_paths
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) :
    ∃ N : ℤ → Ω → C(Time, ℝ),
      (∀ i, Measurable (N i)) ∧
      (∀ i, IsBrownianReal (fun t ω => N i ω t) P) ∧
      (∀ p : Fin 2, iIndepFun (fun n : ℤ => N (2 * n + (p.val : ℤ))) P) ∧
      (∀ i j, IdentDistrib (N i) (N j) P P) ∧
      ∀ᵐ ω ∂P, ∀ i t, N i ω t = (B (i + 1) t ω - B i t ω) / Real.sqrt 2 := by
  classical
  have hex (i : ℤ) := exists_measurable_continuousMap_version (B i)
    (fun t => ((hB.stronglyAdapted i t).measurable.mono (F.le t) le_rfl)) (hB.1 i).1.cont
  choose U hUm hUeq using hex
  have hUi : iIndepFun U P := iIndepFun_continuousMap_iff.mpr
    (hB.2.1.process_congr (fun i t => (hUeq i).mono (fun ω hω => (hω t).symm)))
  have hUB (i : ℤ) : IsBrownianReal (fun t ω => U i ω t) P :=
    ⟨(hB.1 i).1.toIsPreBrownianReal.congr
      (fun t => (hUeq i).mono (fun ω hω => (hω t).symm)),
      Eventually.of_forall (fun ω => (U i ω).continuous)⟩
  let N : ℤ → Ω → C(Time, ℝ) := fun i ω => (Real.sqrt 2)⁻¹ • (U (i + 1) ω - U i ω)
  have hNm (i : ℤ) : Measurable (N i) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (((ContinuousMap.measurable_eval t).comp (hUm (i + 1))).sub
      ((ContinuousMap.measurable_eval t).comp (hUm i))).const_mul _
  have hNB (i : ℤ) : IsBrownianReal (fun t ω => N i ω t) P := by
    have hh := normalized_difference_isBrownian (hUB (i + 1)) (hUB i)
      ((iIndepFun_continuousMap_iff.mp hUi).indepFun (by omega : i + 1 ≠ i))
    simpa only [N, ContinuousMap.coe_smul, ContinuousMap.coe_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using! hh
  refine ⟨N, hNm, hNB, ?_, fun i j => identDistrib_brownian_continuousMap (hNm i) (hNm j) (hNB i) (hNB j), ?_⟩
  · intro p
    have hpair := iIndepFun_disjoint_pair hUm hUi
      (fun n : ℤ => 2 * n + (p.val : ℤ) + 1) (fun n : ℤ => 2 * n + (p.val : ℤ))
      (by intro k l hkl; exact ⟨by omega, by omega, by omega, by omega⟩)
    exact hpair.comp (fun _ z => (Real.sqrt 2)⁻¹ • (z.1 - z.2))
      (fun _ => ContinuousMap.measurable_iff_eval.mpr (fun t =>
        (((ContinuousMap.measurable_eval t).comp measurable_fst).sub
          ((ContinuousMap.measurable_eval t).comp measurable_snd)).const_mul _))
  · filter_upwards [ae_all_iff.mpr hUeq] with ω hω
    intro i t
    simp only [N, ContinuousMap.coe_smul, ContinuousMap.coe_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, hω, div_eq_mul_inv, mul_comm]

/-- A compact unnormalized driver obtained from a standard normalized path. -/
def besselUnnormalizedNoisePrefix (T : Time) (w : C(Time, ℝ)) : C(Icc (0 : Time) T, ℝ) :=
  ⟨fun t => Real.sqrt 2 * w t, continuous_const.mul (w.continuous.comp continuous_subtype_val)⟩

theorem measurable_besselUnnormalizedNoisePrefix (T : Time) :
    Measurable (besselUnnormalizedNoisePrefix T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (t : Time)).const_mul _

/-- For every supplied family of actual zero-start Bessel paths, its compact
prefix suprema have a common law and are mutually independent within each
parity class. The conclusion is insensitive to arbitrary values on the
exceptional null set of the supplied family. This closes the independence
input used in Step 2 of Lemma 8.17 from the original BrownianFamily. -/
theorem BrownianFamily.bessel_prefix_parity
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 0 ≤ β) (Q : ℤ → Time → Ω → ℝ)
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i + 1) t ω - B i t ω) (fun t => Q i t ω)) (T : Time) :
    (∀ p : Fin 2, iIndepFun (fun n : ℤ => fun ω =>
      besselPrefixSup (fun t => Q (2 * n + (p.val : ℤ)) t ω) 0 T) P) ∧
    ∀ i j, IdentDistrib (fun ω => besselPrefixSup (fun t => Q i t ω) 0 T)
      (fun ω => besselPrefixSup (fun t => Q j t ω) 0 T) P P := by
  obtain ⟨N, hNm, hNB, hNI, hNL, hNeq⟩ := hB.exists_normalized_gap_paths
  obtain ⟨f, hf, hfm, hfeq⟩ := exists_bessel_prefix_functional β hβ T
  let g := f ∘ besselUnnormalizedNoisePrefix T
  have hgm : Measurable g := hfm.comp (measurable_besselUnnormalizedNoisePrefix T)
  have hZeq (i : ℤ) : (g ∘ N i) =ᵐ[P] (fun ω => besselPrefixSup (fun t => Q i t ω) 0 T) := by
    filter_upwards [hNeq, hQ i] with ω hN hq
    let G : Time → ℝ := fun t => B (i + 1) t ω - B i t ω
    have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hG : G = fun t => Real.sqrt 2 * N i ω t := by
      funext t
      rw [hN i t]
      dsimp only [G]
      field_simp
    have hGc : Continuous G := hG ▸ continuous_const.mul (N i ω).continuous
    have he : besselUnnormalizedNoisePrefix T (N i ω) = besselNoisePrefix G hGc T := by
      ext t
      exact (congrFun hG (t : Time)).symm
    change f (besselUnnormalizedNoisePrefix T (N i ω)) = _
    rw [he]
    exact hfeq G (fun t => Q i t ω) hGc hq
  refine ⟨?_, ?_⟩
  · intro p
    exact ((hNI p).comp (fun _ => g) (fun _ => hgm)).congr
      (fun n => hZeq (2 * n + (p.val : ℤ)))
  · intro i j
    exact (IdentDistrib.of_ae_eq (hgm.comp (hNm i)).aemeasurable (hZeq i)).symm.trans
      (((hNL i j).comp hgm).trans
        (IdentDistrib.of_ae_eq (hgm.comp (hNm j)).aemeasurable (hZeq j)))

/-- Simultaneous actual Bessel controls for any countable collection of
deterministic starting times. The time variable in `Q a i` is elapsed time
from `s a`; its driver is exactly the difference of the two original
Brownian increments after that deterministic start. The original shifted
filtration provides adaptation, and each restart retains the proven parity
independence and common prefix law. -/
theorem BrownianFamily.exists_countable_shifted_bessel_gaps
    {Ω α : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [Countable α] {F : Filtration Time m} {B : Particles Ω}
    (hB : BrownianFamily P F B) (β : ℝ) (hβ : 1 ≤ β) (s : α → Time) :
    ∃ Q : α → ℤ → Time → Ω → ℝ,
      (∀ a i, StronglyAdapted (brownianShiftFiltration F (s a)) (Q a i)) ∧
      (∀ᵐ ω ∂P, ∀ a i,
        NonnegativeReciprocalPath β
          (fun t => (B (i + 1) (s a + t) ω - B (i + 1) (s a) ω) -
            (B i (s a + t) ω - B i (s a) ω)) (fun t => Q a i t ω) ∧
        ∀ t, 0 < t → 0 < Q a i t ω) ∧
      ∀ a T,
        (∀ p : Fin 2, iIndepFun (fun n : ℤ => fun ω =>
          besselPrefixSup (fun t => Q a (2 * n + (p.val : ℤ)) t ω) 0 T) P) ∧
        ∀ i j, IdentDistrib (fun ω => besselPrefixSup (fun t => Q a i t ω) 0 T)
          (fun ω => besselPrefixSup (fun t => Q a j t ω) 0 T) P P := by
  classical
  have hex (a : α) (i : ℤ) := exists_zero_bessel_gap (hB.deterministicShift (s a)) β hβ i
  choose Q hQa hQ using hex
  refine ⟨Q, hQa, ?_, ?_⟩
  · exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun i => hQ a i))
  · intro a T
    exact (hB.deterministicShift (s a)).bessel_prefix_parity β (by linarith) (Q a)
      (fun i => (hQ a i).mono (fun _ h => h.1)) T

/-- Simultaneous zero-start controls at time zero, with the source parity
law included in the existence contract. -/
theorem BrownianFamily.exists_bessel_gaps_with_parity
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω}
    (hB : BrownianFamily P F B) (β : ℝ) (hβ : 1 ≤ β) :
    ∃ Q : ℤ → Time → Ω → ℝ,
      (∀ i, StronglyAdapted F (Q i)) ∧
      (∀ᵐ ω ∂P, ∀ i,
        NonnegativeReciprocalPath β (fun t => B (i + 1) t ω - B i t ω)
          (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) ∧
      ∀ T,
        (∀ p : Fin 2, iIndepFun (fun n : ℤ => fun ω =>
          besselPrefixSup (fun t => Q (2 * n + (p.val : ℤ)) t ω) 0 T) P) ∧
        ∀ i j, IdentDistrib (fun ω => besselPrefixSup (fun t => Q i t ω) 0 T)
          (fun ω => besselPrefixSup (fun t => Q j t ω) 0 T) P P := by
  classical
  choose Q hQa hQ using (fun i : ℤ => exists_zero_bessel_gap hB β hβ i)
  exact ⟨Q, hQa, ae_all_iff.mpr hQ, fun T => hB.bessel_prefix_parity β (by linarith) Q
    (fun i => (hQ i).mono (fun _ h => h.1)) T⟩

end
end InfiniteDyson
