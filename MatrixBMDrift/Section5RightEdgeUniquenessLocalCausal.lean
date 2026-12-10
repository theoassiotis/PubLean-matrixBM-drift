module

public import MatrixBMDrift.Section5RightEdgeUniquenessCausal

/-! Interior causal factorization of actual edge chains using the supplied
one-wall equations; no scalar Feller nonarrival condition is imposed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration Time mΩ} {m : ℕ} {B : Fin (m+1) → Time → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a : ℝ → ℝ} {b : Fin (m+1) → ℝ → ℝ} {side : Bool}
  {ξ : Ω → Row (m+1)}

/-- The original edge chain stays weakly ordered at every time, in its
specified orientation. This follows from its literal wall bounds. -/
theorem section5RightEdge_actualChain_order
    (S : ActualEdgeChain hB hBa hind I a b side ξ) :
    ∀ᵐ ω ∂P, ∀ t, ∀ i : Fin m,
      if side then S.path t ω i.succ ≤ S.path t ω i.castSucc
        else S.path t ω i.castSucc ≤ S.path t ω i.succ := by
  have hT (T : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (T : Time), ∀ i : Fin m,
      if side then S.path t ω i.succ ≤ S.path t ω i.castSucc
        else S.path t ω i.castSucc ≤ S.path t ω i.succ := by
    obtain ⟨Q⟩ := S.finitePrefix (fun _ => (T : Time))
    filter_upwards [Q.path_eq,Q.successor_walls,
      ae_all_iff.mpr (fun i => (Q.equation i).lower_bound),
      ae_all_iff.mpr (fun i => (Q.equation i).upper_bound)] with ω he hw hl hu t ht i
    by_cases hs : side = false
    ·
      have h := hl i.succ t ht
      have hw := (hw t ht i).1
      simp only [hs,Bool.false_eq_true,ite_false] at hw ⊢
      rw [hw,he t ht i.succ] at h
      exact h
    · have hs : side = true := Bool.eq_true_of_not_eq_false hs
      have h := hu i.succ t ht
      have hw := (hw t ht i).1
      simp only [hs,ite_true] at hw ⊢
      rw [hw,he t ht i.succ] at h
      exact h
  filter_upwards [ae_all_iff.mpr hT] with ω h t i
  exact h ⌈t⌉₊ t (Nat.le_ceil t) i

def edgeSingletonWalls (hasPred side : Bool) : InterlacingWallIndices (Fin 1) (Fin 1) where
  lower _ := if hasPred && !side then some 0 else none
  upper _ := if hasPred && side then some 0 else none
  ordered := by intro i j k hl hu; cases hasPred <;> cases side <;> simp_all

/-- Reexpress one actual edge coordinate as the checked supplied singleton
row equation, naming precisely its true predecessor contact. -/
def section5RightEdge_singletonPrefix
    (S : ActualEdgeChain hB hBa hind I a b side ξ) (v : ℝ) (i : Fin (m+1))
    (T : Time) (Q : ActualEdgeChainPrefix hB hBa hind a b side
      S.path S.lowerPush S.upperPush (fun _ => T)) :
    SuppliedRankedReflectedPrefix P (fun _ : Fin 1 => B i) (fun _ => hB i) ℱ
      (fun _ => hBa i) (fun _ => hind i) (fun z => Real.sqrt (2*a z)) (b i)
      (edgeSingletonWalls (i.val ≠ 0) side)
      (fun t ω _ => S.path t ω i)
      (fun t ω _ => if _hi : i.val = 0 then v else S.path t ω ⟨i.val-1,by omega⟩)
      (fun _ => T) where
  lower _ := Q.lower i
  upper _ := Q.upper i
  equation _ := Q.equation i
  path_eq := Q.path_eq.mono fun _ h t ht _ => h t ht i
  lower_rank _ := by
    filter_upwards [Q.path_eq,Q.base_walls,Q.successor_walls,(Q.equation i).lower_contact]
      with ω he hb hs hc
    filter_upwards [hc,ae_restrict_mem measurableSet_Iic] with t hcontact ht
    have hcontact := (he t ht i).symm.trans hcontact
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst i
      rw [(hb t ht).1] at hcontact
      linarith
    · let j : Fin m := ⟨i.val-1,by omega⟩
      have hji : j.succ = i := Fin.ext (by dsimp [j]; omega)
      have hw := hs t ht j
      by_cases hside : side = false
      ·
        simp only [hside,Bool.false_eq_true,ite_false] at hw
        refine ⟨0,?_,?_⟩
        · simp [edgeSingletonWalls,hi,hside]
        · rw [dite_eq_right hi]
          have hw' : Q.lower i ω t = S.path t ω j.castSucc := by simpa only [hji] using hw.1
          exact hcontact.trans (hw'.trans (congrArg (S.path t ω) (Fin.ext rfl)))
      · have hside : side = true := Bool.eq_true_of_not_eq_false hside
        simp only [hside,ite_true] at hw
        rw [← hji,hw.2] at hcontact
        linarith
  upper_rank _ := by
    filter_upwards [Q.path_eq,Q.base_walls,Q.successor_walls,(Q.equation i).upper_contact]
      with ω he hb hs hc
    filter_upwards [hc,ae_restrict_mem measurableSet_Iic] with t hcontact ht
    have hcontact := (he t ht i).symm.trans hcontact
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst i
      rw [(hb t ht).2] at hcontact
      linarith
    · let j : Fin m := ⟨i.val-1,by omega⟩
      have hji : j.succ = i := Fin.ext (by dsimp [j]; omega)
      have hw := hs t ht j
      by_cases hside : side = false
      ·
        simp only [hside,Bool.false_eq_true,ite_false] at hw
        rw [← hji,hw.2] at hcontact
        linarith
      · have hside : side = true := Bool.eq_true_of_not_eq_false hside
        simp only [hside,ite_true] at hw
        refine ⟨0,?_,?_⟩
        · simp [edgeSingletonWalls,hi,hside]
        · rw [dite_eq_right hi]
          have hw' : Q.upper i ω t = S.path t ω j.castSucc := by simpa only [hji] using hw.1
          exact hcontact.trans (hw'.trans (congrArg (S.path t ω) (Fin.ext rfl)))

/-- Interior one-coordinate causal readout, with only its genuine
predecessor history as an additional input. Scalar Feller tests are absent. -/
theorem section5RightEdge_actualChain_coordinatePrefixReadout
    (S : ActualEdgeChain hB hBa hind I a b side ξ)
    (hξ : StronglyMeasurable[ℱ 0] ξ) {v : ℝ} (hv : v ∈ I)
    (E : ScalarInteriorExhaustion I v) (i : Fin (m+1))
    (L K : ℝ≥0) (hb : LipschitzOnWith L (b i) I)
    (hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K : ℝ)*ρ |x-y|)
    (T : Time) :
    ∃ F : ReflectedRowHistory (Fin 1 → ℝ) (Fin 1 → ℝ) (Fin 1 → ℝ) T →
        Iic T → Fin 1 → ℝ,
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T,
        (fun _ : Fin 1 => S.path t.val ω i) = F
          ((fun _ => ξ ω i),(fun s _ => B i s.val ω),
            (fun s _ => if _hi : i.val = 0 then v else S.path s.val ω ⟨i.val-1,by omega⟩)) t := by
  let D := fun _ : Fin 1 => B i
  let X := fun t ω (_ : Fin 1) => S.path t ω i
  let Y := fun t ω (_ : Fin 1) =>
    if _hi : i.val = 0 then v else S.path t ω ⟨i.val-1,by omega⟩
  let x := fun ω (_ : Fin 1) => ξ ω i
  let w := edgeSingletonWalls (i.val ≠ 0) side
  have hXA : StronglyAdapted ℱ X := fun t =>
    (continuous_pi fun _ => continuous_apply i).comp_stronglyMeasurable (S.adapted t)
  have hYA : StronglyAdapted ℱ Y := by
    by_cases hi : i.val = 0
    · simpa only [Y,dite_eq_left hi] using
        (show StronglyAdapted ℱ (fun _ _ (_ : Fin 1) => v) from fun _ => stronglyMeasurable_const)
    · simpa only [Y,dite_eq_right hi] using
        (show StronglyAdapted ℱ (fun t ω (_ : Fin 1) => S.path t ω ⟨i.val-1,by omega⟩) from
          fun t => (continuous_pi fun _ => continuous_apply (⟨i.val-1,by omega⟩ : Fin (m+1))).comp_stronglyMeasurable
            (S.adapted t))
  have hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    S.continuous.mono fun _ h => continuous_pi fun _ => (continuous_apply i).comp h
  have hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [S.continuous] with ω h
    by_cases hi : i.val = 0
    · simpa only [Y,dite_eq_left hi] using
        (show Continuous (fun _ : Time => fun _ : Fin 1 => v) from continuous_const)
    · simpa only [Y,dite_eq_right hi] using
        (show Continuous (fun t => fun _ : Fin 1 => S.path t ω ⟨i.val-1,by omega⟩) from
          continuous_pi fun _ => (continuous_apply (⟨i.val-1,by omega⟩ : Fin (m+1))).comp h)
  have hxA : StronglyMeasurable[ℱ 0] x :=
    (continuous_pi fun _ => continuous_apply i).comp_stronglyMeasurable hξ
  have hx : X 0 =ᵐ[P] x := S.initial.mono fun _ h => congrArg (fun z => fun _ : Fin 1 => z i) h
  have hXI : ∀ᵐ ω ∂P, ∀ t j, X t ω j ∈ I := S.interior.mono fun _ h t _ => h t i
  have hYI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ j, Y t ω j ∈ I := by
    filter_upwards [S.interior] with ω h t
    refine ⟨fun j k hjk => (hjk.ne (Subsingleton.elim j k)).elim,fun _ => ?_⟩
    by_cases hi : i.val = 0
    · simpa only [Y,dite_eq_left hi] using hv
    · simpa only [Y,dite_eq_right hi] using h t (⟨i.val-1,by omega⟩ : Fin (m+1))
  have hInc : ∀ᵐ ω ∂P, ∀ t,
      (∀ j k, w.lower j = some k → Y t ω k ≤ X t ω j) ∧
      (∀ j k, w.upper j = some k → X t ω j ≤ Y t ω k) := by
    filter_upwards [section5RightEdge_actualChain_order S] with ω ho t
    by_cases hi : i.val = 0
    · constructor <;> intro j k h <;> simp [w,edgeSingletonWalls,hi] at h
    · let j : Fin m := ⟨i.val-1,by omega⟩
      have hji : j.succ = i := Fin.ext (by dsimp [j]; omega)
      have h := ho t j
      by_cases hs : side = false
      · simp only [hs,Bool.false_eq_true,ite_false] at h
        constructor
        · intro q k _
          simp only [X,Y,dite_eq_right hi]
          have hp : j.castSucc = (⟨i.val-1,by omega⟩ : Fin (m+1)) := Fin.ext rfl
          simpa only [hji,hp] using h
        · intro q k hk
          simp [w,edgeSingletonWalls,hs] at hk
      · have hs : side = true := Bool.eq_true_of_not_eq_false hs
        simp only [hs,ite_true] at h
        constructor
        · intro q k hk
          simp [w,edgeSingletonWalls,hs] at hk
        · intro q k _
          simp only [X,Y,dite_eq_right hi]
          have hp : j.castSucc = (⟨i.val-1,by omega⟩ : Fin (m+1)) := Fin.ext rfl
          simpa only [hji,hp] using h
  have hPref (U : Time) : Nonempty (SuppliedRankedReflectedPrefix P D (fun _ => hB i) ℱ
      (fun _ => hBa i) (fun _ => hind i) (fun z => Real.sqrt (2*a z)) (b i) w X Y (fun _ => U)) := by
    obtain ⟨Q⟩ := S.finitePrefix (fun _ => U)
    exact ⟨section5RightEdge_singletonPrefix S v i U Q⟩
  exact suppliedRandomLiveReflectedRow_factorsThrough_inputPrefix ℱ D (fun _ => hB i)
    (fun _ => hBa i) (fun _ => hind i) E w x hxA X Y hXA hYA hXC hYC L K hb hσ hρ
    hnoise hx hXI hYI hInc hPref T

/-- The entire standalone edge prefix is a measurable functional of its
own initial edge and its original Brownian prefixes. The induction removes
all predecessor-history inputs; no scalar endpoint nonarrival is assumed. -/
theorem section5RightEdge_actualChain_localPrefixReadout
    (S : ActualEdgeChain hB hBa hind I a b side ξ)
    (hξ : StronglyMeasurable[ℱ 0] ξ) {v : ℝ} (hv : v ∈ I)
    (E : ScalarInteriorExhaustion I v)
    (L : Fin (m+1) → ℝ≥0) (K : ℝ≥0) (hb : ∀ i, LipschitzOnWith (L i) (b i) I)
    (hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K : ℝ)*ρ |x-y|)
    (T : Time) :
    ∃ F : (Row (m+1) × (Iic T → Row (m+1))) → Iic T → Row (m+1),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T,
        S.path t.val ω = F (ξ ω,fun s i => B i s.val ω) t := by
  let Input := Row (m+1) × (Iic T → Row (m+1))
  have hEach (i : Fin (m+1)) : ∃ F : Input → Iic T → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, ∀ t : Iic T, S.path t.val ω i = F (ξ ω,fun s j => B j s.val ω) t := by
    induction i using Fin.induction with
    | zero =>
      obtain ⟨G,hG,hRead⟩ := section5RightEdge_actualChain_coordinatePrefixReadout
        S hξ hv E 0 (L 0) K (hb 0) hσ hρ hnoise T
      let add (p : Input) : ReflectedRowHistory (Fin 1 → ℝ) (Fin 1 → ℝ) (Fin 1 → ℝ) T :=
        ((fun _ => p.1 0),(fun s _ => p.2 s 0),fun _ _ => v)
      have hAdd : Measurable add :=
        (Measurable.of_eval fun _ => (measurable_pi_apply 0).comp measurable_fst).prodMk
          ((Measurable.of_eval fun t => Measurable.of_eval fun _ =>
            (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp measurable_snd)).prodMk measurable_const)
      let F : Input → Iic T → ℝ := fun p t => G (add p) t 0
      have hF : Measurable F := Measurable.of_eval fun t =>
        ((measurable_pi_apply 0).comp ((measurable_pi_apply t).comp hG)).comp hAdd
      refine ⟨F,hF,?_⟩
      filter_upwards [hRead] with ω hr t
      simpa [F,add] using congrFun (hr t) 0
    | succ j ih =>
      obtain ⟨H,hH,hPrev⟩ := ih
      obtain ⟨G,hG,hRead⟩ := section5RightEdge_actualChain_coordinatePrefixReadout
        S hξ hv E j.succ (L j.succ) K (hb j.succ) hσ hρ hnoise T
      let add (p : Input) : ReflectedRowHistory (Fin 1 → ℝ) (Fin 1 → ℝ) (Fin 1 → ℝ) T :=
        ((fun _ => p.1 j.succ),(fun s _ => p.2 s j.succ),fun s _ => H p s)
      have hAdd : Measurable add :=
        (Measurable.of_eval fun _ => (measurable_pi_apply j.succ).comp measurable_fst).prodMk
          ((Measurable.of_eval fun t => Measurable.of_eval fun _ =>
            (measurable_pi_apply j.succ).comp ((measurable_pi_apply t).comp measurable_snd)).prodMk
              (Measurable.of_eval fun t => Measurable.of_eval fun _ => (measurable_pi_apply t).comp hH))
      let F : Input → Iic T → ℝ := fun p t => G (add p) t 0
      have hF : Measurable F := Measurable.of_eval fun t =>
        ((measurable_pi_apply 0).comp ((measurable_pi_apply t).comp hG)).comp hAdd
      refine ⟨F,hF,?_⟩
      filter_upwards [hPrev,hRead] with ω hp hr t
      have hnot : j.succ.val ≠ 0 := by simp
      have hInput :
          ((fun _ : Fin 1 => ξ ω j.succ),(fun s (_ : Fin 1) => B j.succ s.val ω),
            (fun s (_ : Fin 1) => if hi : j.succ.val = 0 then v
              else S.path s.val ω ⟨j.succ.val-1,by omega⟩)) =
            add (ξ ω,fun s i => B i s.val ω) := by
        dsimp only [add]
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · funext s q
            dsimp only
            rw [dite_eq_right hnot]
            exact (congrArg (S.path s.val ω) (Fin.ext (by simp))).trans (hp s)
      have hr := congrFun (hr t) 0
      rw [hInput] at hr
      exact hr
  choose F hF hEq using hEach
  refine ⟨fun p t i => F i p t,
    Measurable.of_eval fun t => Measurable.of_eval fun i => (measurable_pi_apply t).comp (hF i),?_⟩
  filter_upwards [ae_all_iff.mpr hEq] with ω h t
  exact funext fun i => h i t

/-- A Borel continuous-path readout for the entire supplied edge system,
without scalar Feller hypotheses on the predecessor-protected ranks. -/
theorem section5RightEdge_actualChain_localAllTimeReadout
    (S : ActualEdgeChain hB hBa hind I a b side ξ)
    (hξ : StronglyMeasurable[ℱ 0] ξ) {v : ℝ} (hv : v ∈ I)
    (E : ScalarInteriorExhaustion I v)
    (L : Fin (m+1) → ℝ≥0) (K : ℝ≥0) (hb : ∀ i, LipschitzOnWith (L i) (b i) I)
    (hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K : ℝ)*ρ |x-y|) :
    ∃ F : (Row (m+1) × (Time → Row (m+1))) → C(Time, Row (m+1)),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t,
        S.path t ω = F (section5RightEdgeInput ξ B ω) t := by
  let D : Time → Ω → Row (m+1) := reflectedRowDriver B
  let Z : Time → Ω → Unit := fun _ _ => ()
  have hPrefix (T : Time) :
      ∃ F : ReflectedRowHistory (Row (m+1)) (Row (m+1)) Unit T → Iic T → Row (m+1),
        Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T,
          S.path t.val ω = F (reflectedRowHistory ξ D Z T ω) t := by
    obtain ⟨F,hF,hRead⟩ := section5RightEdge_actualChain_localPrefixReadout S hξ hv E L K
      hb hσ hρ hnoise T
    let dropUnit (p : ReflectedRowHistory (Row (m+1)) (Row (m+1)) Unit T) := (p.1,p.2.1)
    have hDrop : Measurable dropUnit := measurable_fst.prodMk measurable_snd.fst
    exact ⟨F ∘ dropUnit,hF.comp hDrop,hRead⟩
  obtain ⟨F,hF,hRead⟩ := exists_measurable_reflectedRow_allTimeReadout
    P ξ D Z S.path S.continuous hPrefix
  let addUnit (p : Row (m+1) × (Time → Row (m+1))) :
      ReflectedRowFullHistory (Row (m+1)) (Row (m+1)) Unit :=
    (p.1,p.2,fun _ => ())
  have hAdd : Measurable addUnit := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  exact ⟨F ∘ addUnit,hF.comp hAdd,hRead⟩

private theorem edgeBesq_noise_modulus {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt (2*(2*x))-Real.sqrt (2*(2*y)))^2 ≤ 4*|x-y| := by
  have hx₂ := Real.sq_sqrt (show 0 ≤ 2*(2*x) by positivity)
  have hy₂ := Real.sq_sqrt (show 0 ≤ 2*(2*y) by positivity)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h := Real.sqrt_le_sqrt (show 2*(2*x) ≤ 2*(2*y) by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2*(2*x))) (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have h := Real.sqrt_le_sqrt (show 2*(2*y) ≤ 2*(2*x) by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2*(2*y))) (sub_nonneg.mpr h)]

/-- For the literal alternating BESQ edge schedule all coefficient
hypotheses of causal factorization are proved. Only the supplied original
edge system and measurability of its initial edge remain as inputs. -/
theorem section5RightEdge_besq_actualChain_allTimeReadout
    {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (rate : Row n) (hr : ∀ i, 0 ≤ rate i)
    (e : Fin (m+1) → Level n)
    (S : ActualEdgeChain hB hBa hind (Ioi 0) (fun z => 2*z)
      (fun i => levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate (e i)) false ξ)
    (hξ : StronglyMeasurable[ℱ 0] ξ) :
    ∃ F : (Row (m+1) × (Time → Row (m+1))) → C(Time, Row (m+1)),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t,
        S.path t ω = F (section5RightEdgeInput ξ B ω) t := by
  choose L hL using fun i => section5RightEdge_besq_levelDrift_lipschitz hν rate hr (e i)
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion isOpen_Ioi ordConnected_Ioi
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
  apply section5RightEdge_actualChain_localAllTimeReadout S hξ zero_lt_one E L 4 hL
    (by fun_prop) scalarLinearYWModulus
  intro x hx y hy _
  exact edgeBesq_noise_modulus hx hy

end MatrixBMDrift
