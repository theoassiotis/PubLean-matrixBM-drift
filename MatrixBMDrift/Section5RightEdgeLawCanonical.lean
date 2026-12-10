module

public import MatrixBMDrift.Section5RightEdgeUniquenessLocalCausal
public import MatrixBMDrift.CanonicalReflectedCompatibility
public import MatrixBMDrift.Section4CanonicalUniqueness
public import MatrixBMDrift.Section5BesqArrayLawCoupling
public import MatrixBMDrift.Section5BesqArrayLawPullback

/-! Canonical singleton laws of the original standalone edge equations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum
namespace MatrixBMDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration Time mΩ} {m : ℕ} {B : Fin (m+1) → Time → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {b : Fin (m+1) → ℝ → ℝ} {side : Bool}
  {ξ : Ω → Row (m+1)}

/-- The actual finite-prefix equations imply the receiving paper's literal
uniform-sum equation, with the actual original pushes. -/
theorem section5RightEdge_actualChain_itoSum
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b side ξ) (i : Fin (m+1)) (t : Time) :
    TendstoInMeasure P
      (itoSum (fun s ω => Real.sqrt (2*a (S.path s ω i))) (B i) t) atTop
      (fun ω => S.path t ω i-S.path 0 ω i-
        (∫ s in (0 : ℝ)..(t : ℝ), b i (S.path s.toNNReal ω i))-
          S.lowerPush t ω i+S.upperPush t ω i) := by
  obtain ⟨Q⟩ := S.finitePrefix (fun _ => t)
  let E := Q.equation i
  have hIto := continuousLocalIto_leftSum_tendstoInMeasure
    (hB i) ℱ (hBa i) (hind i) E.noise E.noise_adapted E.noise_continuous t
  rw [← itoSum_eq_randomLeftSum E.noise (B i) t] at hIto
  have hsums : ∀ r, itoSum E.noise (B i) t r =ᵐ[P]
      itoSum (fun s ω => Real.sqrt (2*a (S.path s ω i))) (B i) t r := by
    intro r
    filter_upwards [E.noise_prefix,Q.path_eq] with ω hn hp
    rw [itoSum_eq_randomLeftSum,itoSum_eq_randomLeftSum]
    simp only [randomLeftSum,simpleItoSum]
    apply Finset.sum_congr rfl
    intro l hl
    have hlt := uniformItoTime_le t r l (Finset.mem_range.mp hl).le
    rw [hn _ hlt,hp _ hlt]
  have h := hIto.congr_left hsums
  apply TendstoInMeasure.congr_right _ h
  filter_upwards [E.integral_equation,E.drift_prefix,Q.path_eq,Q.push_eq] with ω he hd hp hk
  have hInt : (∫ s in Ioc (0 : ℝ) (t : ℝ), E.drift s.toNNReal ω) =
      ∫ s in (0 : ℝ)..(t : ℝ), b i (S.path s.toNNReal ω i) := by
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.coe_nonneg)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have ht : s.toNNReal ≤ t := (Real.toNNReal_le_toNNReal hs.2).trans_eq (Real.toNNReal_coe (r := t))
    change E.drift s.toNNReal ω = _
    rw [hd _ ht,hp _ ht]
  have hh := he t le_rfl
  change E.path t ω-E.path 0 ω-_
    -(E.lowerPush ω t-E.upperPush ω t) = _ at hh
  rw [hp t le_rfl,hp 0 (show 0 ≤ t from bot_le),hInt,(hk t le_rfl i).1,(hk t le_rfl i).2] at hh
  linarith only [hh]

private theorem edge_push_const_of_prefix_contact
    (k : StieltjesFunction Time) {x w : Time → ℝ} {T s t : Time}
    (hc : ∀ᵐ u ∂k.measure.restrict (Iic T), x u=w u)
    (hst : s≤t) (ht : t≤T) (ha : ∀ u∈Icc s t, x u≠w u) : k t=k s := by
  apply Eq.symm
  apply InterlacingDiffusions.Reflection.stieltjes_eq_of_measure_Ioc_zero k hst
  have hc' : ∀ᵐ u ∂k.measure.restrict (Ioc s t), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (show Ioc s t ⊆ Iic T from
      fun u hu => hu.2.trans ht) hc,ae_restrict_mem measurableSet_Ioc] with u hu hm
    exact ha u ⟨hm.1.le,hm.2⟩ hu
  simpa only [ae_iff,not_false_eq_true,Set.ofPred_true,Measure.restrict_apply_univ] using hc'

/-- Inactive actual pushes vanish on one all-time event. -/
theorem section5RightEdge_actualChain_inactivePushes
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b side ξ) :
    ∀ᵐ ω ∂P, ∀ t,
      S.lowerPush t ω 0=0 ∧ S.upperPush t ω 0=0 ∧
      ∀ j : Fin m, if side then S.lowerPush t ω j.succ=0 else S.upperPush t ω j.succ=0 := by
  have h (N : ℕ) : ∀ᵐ ω ∂P, ∀ t≤(N:Time),
      S.lowerPush t ω 0=0 ∧ S.upperPush t ω 0=0 ∧
      ∀ j : Fin m, if side then S.lowerPush t ω j.succ=0 else S.upperPush t ω j.succ=0 := by
    obtain ⟨Q⟩ := S.finitePrefix (fun _ => (N:Time))
    exact Q.inactive_pushes
  filter_upwards [ae_all_iff.mpr h] with ω h t
  exact h ⌈t⌉₊ t (Nat.le_ceil t)

/-- The true predecessor history for a coordinate, with a harmless positive
constant used for the free first coordinate. -/
def section5RightEdgePredecessor
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b false ξ)
    (i : Fin (m+1)) (t : Time) (ω : Ω) : Row 1 :=
  fun _ => if _hi : i.val=0 then 1 else S.path t ω ⟨i.val-1,by omega⟩

/-- The original right-edge pushes satisfy the optional-wall regulator
condition on one event for all times. -/
theorem section5RightEdge_actualChain_regulators
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b false ξ) :
    ∀ᵐ ω ∂P, ∀ i : Fin (m+1),
      IsWallRegulator (fun t => S.path t ω i)
        (((edgeSingletonWalls (i.val≠0) false).lower 0).map
          fun j t => section5RightEdgePredecessor S i t ω j)
        (fun t => S.lowerPush t ω i) ∧
      IsWallRegulator (fun t => S.path t ω i)
        (((edgeSingletonWalls (i.val≠0) false).upper 0).map
          fun j t => section5RightEdgePredecessor S i t ω j)
        (fun t => S.upperPush t ω i) := by
  have hc (N : ℕ) : ∀ᵐ ω ∂P, ∀ i : Fin (m+1), ∀ (hi : i.val≠0),
      ∀ s t : Time, s≤t → t≤(N:Time) →
      (∀ u∈Icc s t, S.path u ω i≠S.path u ω ⟨i.val-1,by omega⟩) →
      S.lowerPush t ω i=S.lowerPush s ω i := by
    obtain ⟨Q⟩ := S.finitePrefix (fun _ => (N:Time))
    filter_upwards [Q.path_eq,Q.push_eq,Q.successor_walls,
      ae_all_iff.mpr (fun i => (Q.equation i).lower_contact)] with ω hp hk hw hcontact i hi s t hst ht ha
    let j : Fin m := ⟨i.val-1,by omega⟩
    have hji : j.succ=i := Fin.ext (by dsimp [j]; omega)
    have hwall (u : Time) (hu : u≤(N:Time)) :
        Q.lower i ω u=S.path u ω ⟨i.val-1,by omega⟩ := by
      have h := (hw u hu j).1
      have hp : j.castSucc=(⟨i.val-1,by omega⟩ : Fin (m+1)) := Fin.ext rfl
      simpa only [Bool.false_eq_true,ite_false,hji,hp] using h
    have he := edge_push_const_of_prefix_contact ((Q.equation i).lowerPush ω)
      (hcontact i) hst ht (by
        intro u hu
        rw [hp u (hu.2.trans ht),hwall u (hu.2.trans ht)]
        exact ha u hu)
    rw [(hk t ht i).1,(hk s (hst.trans ht) i).1] at he
    exact he
  filter_upwards [S.push_regular,section5RightEdge_actualChain_inactivePushes S,
    ae_all_iff.mpr hc] with ω hr hz hc i
  have hu (t : Time) : S.upperPush t ω i=0 := by
    refine Fin.cases (hz t).2.1 (fun j => ?_) i
    simpa only [Bool.false_eq_true,ite_false] using (hz t).2.2 j
  have hNone (K : Time → ℝ) (hK : ∀ t, K t=0) :
      IsWallRegulator (fun t => S.path t ω i) none K := by
    have hfun : K=fun _ => 0 := funext hK
    subst K
    exact ⟨rfl,continuous_const,monotone_const,fun _ _ => rfl,by simp⟩
  constructor
  · by_cases hi : i.val=0
    · have hi0 : i=0 := Fin.ext hi
      simpa [edgeSingletonWalls,hi] using
        hNone (fun t => S.lowerPush t ω i) (fun t => hi0 ▸ (hz t).1)
    · refine ⟨(hr i).1.2.2,(hr i).1.1,(hr i).1.2.1,?_,?_⟩
      · simp [edgeSingletonWalls,hi]
      · intro w hw s t hst ha
        have hw' : w=(fun u => S.path u ω ⟨i.val-1,by omega⟩) := by
          simpa [edgeSingletonWalls,hi,section5RightEdgePredecessor] using hw.symm
        subst w
        exact hc ⌈t⌉₊ i hi s t hst (Nat.le_ceil t) ha
  · simpa only [edgeSingletonWalls,Bool.and_false,Bool.false_eq_true,ite_false,Option.map_none]
      using hNone (fun t => S.upperPush t ω i) hu

/-- Geometry of the singleton coordinate and its true predecessor. -/
theorem section5RightEdge_actualChain_singleton_geometry
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b false ξ) (i : Fin (m+1)) :
    ∀ᵐ ω ∂P, (∀ t, section5RightEdgePredecessor S i t ω ∈ positiveChamber 1) ∧
      (∀ t, weakPositiveRow (fun _ : Fin 1 => S.path t ω i)) ∧
      ∀ t, (∀ j k, (edgeSingletonWalls (i.val≠0) false).lower j=some k →
        section5RightEdgePredecessor S i t ω k≤S.path t ω i) ∧
      (∀ j k, (edgeSingletonWalls (i.val≠0) false).upper j=some k →
        S.path t ω i≤section5RightEdgePredecessor S i t ω k) := by
  filter_upwards [S.interior,section5RightEdge_actualChain_order S] with ω hI hO
  refine ⟨?_,?_,?_⟩
  · intro t
    refine ⟨fun j => ?_,fun j k hjk => (hjk.ne (Subsingleton.elim j k)).elim⟩
    by_cases hi : i.val=0
    · simp [section5RightEdgePredecessor,hi]
    · simpa only [section5RightEdgePredecessor,dite_eq_right hi] using hI t ⟨i.val-1,by omega⟩
  · exact fun t => ⟨fun _ => hI t i,fun _ _ _ => le_rfl⟩
  · intro t
    constructor
    · intro j k hk
      by_cases hi : i.val=0
      · simp [edgeSingletonWalls,hi] at hk
      · let q : Fin m := ⟨i.val-1,by omega⟩
        have hqi : q.succ=i := Fin.ext (by dsimp [q]; omega)
        have hp : q.castSucc=(⟨i.val-1,by omega⟩ : Fin (m+1)) := Fin.ext rfl
        simpa only [Bool.false_eq_true,ite_false,hqi,hp,
          section5RightEdgePredecessor,dite_eq_right hi] using hO t q
    · intro j k hk
      simp [edgeSingletonWalls] at hk

/-- Each actual original-driver edge coordinate has the genuine canonical
reflected law, retaining its predecessor, original Brownian motion and both
original pushes. No uniqueness-in-law premise is supplied. -/
theorem section5RightEdge_actualChain_exists_canonical
    (S : ActualEdgeChain hB hBa hind (Ioi 0) a b false ξ) (i : Fin (m+1))
    (R : ScalarDiffusionRegularOn a (b i) (Ioi 0)) :
    ∃ (V : Ω → Section4CanonicalRowPath 1 0) (_hV : Measurable V),
      (∀ᵐ ω ∂P, ∀ t, V ω t=
        (((fun _ : Fin 1 => S.path t ω i),section5RightEdgePredecessor S i t ω),
          (fun _ => S.lowerPush t ω i),(fun _ => S.upperPush t ω i),(fun _ => B i t ω))) ∧
      HasCanonicalReflectedSDER (P.map V) a (b i) (Ioi 0)
        (edgeSingletonWalls (i.val≠0) false) ∧
      (∀ᵐ ω ∂P, Section4CanonicalAdmissibleWalls
        (edgeSingletonWalls (i.val≠0) false) (V ω)) := by
  let X := section5RightEdgePredecessor S i
  let Y := fun t ω (_ : Fin 1) => S.path t ω i
  have hXa : StronglyAdapted ℱ X := by
    change StronglyAdapted ℱ (fun t ω (_ : Fin 1) => if _hi : i.val=0 then 1 else S.path t ω ⟨i.val-1,by omega⟩)
    by_cases hi : i.val=0
    · simpa [hi] using
        (show StronglyAdapted ℱ (fun _ _ (_ : Fin 1) => (1:ℝ)) from fun _ => stronglyMeasurable_const)
    · simpa [hi] using
        (show StronglyAdapted ℱ (fun t ω (_ : Fin 1) => S.path t ω ⟨i.val-1,by omega⟩) from
          fun t => (continuous_pi fun _ => continuous_apply (⟨i.val-1,by omega⟩ : Fin (m+1))).comp_stronglyMeasurable (S.adapted t))
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [S.continuous] with ω h
    change Continuous (fun t => fun _ : Fin 1 => if _hi : i.val=0 then (1:ℝ) else S.path t ω ⟨i.val-1,by omega⟩)
    by_cases hi : i.val=0
    · simpa [hi] using
        (show Continuous (fun _ : Time => fun _ : Fin 1 => (1:ℝ)) from continuous_const)
    · simpa [hi] using
        (continuous_pi fun _ : Fin 1 => (continuous_apply (⟨i.val-1,by omega⟩ : Fin (m+1))).comp h)
  obtain ⟨V,hV,hEq,hSDER⟩ := exists_canonicalReflectedSDER_of_adapted
    (X := X) (Y := Y) (W := fun t ω (_ : Fin 1) => B i t ω)
    (Kplus := fun t ω (_ : Fin 1) => S.lowerPush t ω i)
    (Kminus := fun t ω (_ : Fin 1) => S.upperPush t ω i)
    (edgeSingletonWalls (i.val≠0) false) R ℱ hXa
    (fun t => (continuous_pi fun _ => continuous_apply i).comp_stronglyMeasurable (S.adapted t))
    (fun t => (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (hBa i t))
    (fun t => (continuous_pi fun _ => continuous_apply i).comp_stronglyMeasurable (S.lowerPush_adapted t))
    (fun t => (continuous_pi fun _ => continuous_apply i).comp_stronglyMeasurable (S.upperPush_adapted t))
    (fun _ => hB i) (fun _ => hind i) hXc
    (by
      filter_upwards [S.continuous,section5RightEdge_actualChain_singleton_geometry S i,
        section5RightEdge_actualChain_regulators S] with ω hC hG hR
      refine ⟨continuous_pi fun _ => (continuous_apply i).comp hC,hG.2.1,fun j => ?_⟩
      have hj : j=0 := Subsingleton.elim _ _
      subst j
      exact ⟨fun k hk t => (hG.2.2 t).1 0 k hk,
        fun k hk t => (hG.2.2 t).2 0 k hk,(hR i).1,(hR i).2⟩)
    (fun _ t => section5RightEdge_actualChain_itoSum S i t)
  refine ⟨V,hV,hEq,hSDER,?_⟩
  filter_upwards [hEq,section5RightEdge_actualChain_singleton_geometry S i] with ω he hg
  refine ⟨?_,?_⟩
  · intro t
    rw [he t]
    exact hg.1 t
  · intro t
    rw [he t]
    exact hg.2.2 t

end MatrixBMDrift
