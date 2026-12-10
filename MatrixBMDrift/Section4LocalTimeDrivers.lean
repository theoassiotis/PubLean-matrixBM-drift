module

public import MatrixBMDrift.Section4SuppliedFiltration
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian

/-! Joint Brownian increment contracts for the literal supplied array past.
Whole-path independence is regrouped into vector increment/past independence;
pairwise increment independence alone is not used as a substitute. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- Independent coordinate pairs whose two entries are independent can be
regrouped into two independent full vectors. -/
theorem indepFun_vectors_of_indep_coordinate_pairs
    {Ω ι A C : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace C] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ι → Ω → A) (G : ι → Ω → C)
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (hInd : iIndepFun (fun i ω => (F i ω,G i ω)) P)
    (hOwn : ∀ i, IndepFun (F i) (G i) P) :
    IndepFun (fun ω i => F i ω) (fun ω i => G i ω) P := by
  have hVm : Measurable (fun ω i => F i ω) := Measurable.of_eval hF
  have hWm : Measurable (fun ω i => G i ω) := Measurable.of_eval hG
  apply (indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hWm.aemeasurable).mpr
  calc
    _ = (P.map (fun ω i => (F i ω,G i ω))).map
        (MeasurableEquiv.arrowProdEquivProdArrow A C ι) :=
      (Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow A C ι).measurable
        (Measurable.of_eval fun i => (hF i).prodMk (hG i))).symm
    _ = (Measure.pi (fun i => P.map (fun ω => (F i ω,G i ω)))).map
        (MeasurableEquiv.arrowProdEquivProdArrow A C ι) := by
      rw [hInd.map_fun_eq_pi_map (fun i => ((hF i).prodMk (hG i)).aemeasurable)]
    _ = (Measure.pi (fun i => (P.map (F i)).prod (P.map (G i)))).map
        (MeasurableEquiv.arrowProdEquivProdArrow A C ι) := by
      congr 2
      funext i
      exact (hOwn i).map_prod_eq_prod_map_map (hF i).aemeasurable (hG i).aemeasurable
    _ = (Measure.pi (fun i => P.map (F i))).prod (Measure.pi (fun i => P.map (G i))) :=
      (measurePreserving_arrowProdEquivProdArrow A C ι (fun i => P.map (F i))
        (fun i => P.map (G i))).map_eq
    _ = _ := by
      congr 1
      · exact ((hInd.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).map_fun_eq_pi_map
          (fun i => (hF i).aemeasurable)).symm
      · exact ((hInd.comp (fun _ => Prod.snd) (fun _ => measurable_snd)).map_fun_eq_pi_map
          (fun i => (hG i).aemeasurable)).symm

/-- The whole increment vector is independent of the entire literal vector
past enlarged by its independent initial label. -/
theorem brownianRow_vector_increment_indep_enlarged_past
    {Ω ι C : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : Time → Ω → ι → ℝ)
    (hW : ∀ t, Measurable (W t))
    (hB : ∀ i, IsBrownianReal (fun t ω => W t ω i) P)
    (hInd : iIndepFun (fun i ω t => W t ω i) P)
    (V : Ω → C) (hV : Measurable V)
    (hFresh : IndepFun V (fun ω i t => W t ω i) P)
    {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω i => W t ω i-W s ω i) inferInstance)
      (naturalPast W s ⊔ MeasurableSpace.comap V inferInstance) P := by
  let inc (i : ι) (ω : Ω) := W t ω i-W s ω i
  let past (i : ι) (ω : Ω) (u : Iic s) := W u.val ω i
  have him (i : ι) : Measurable (inc i) :=
    ((measurable_pi_apply i).comp (hW t)).sub ((measurable_pi_apply i).comp (hW s))
  have hpm (i : ι) : Measurable (past i) :=
    Measurable.of_eval fun u => (measurable_pi_apply i).comp (hW u.val)
  have hscalar (i : ι) : IndepFun (inc i) (past i) P := by
    have h := ((hB i).toIsPreBrownianReal.indepFun_shift s).comp
      (measurable_pi_apply (t-s)) measurable_id
    simpa only [inc,past,Function.comp_def,id_eq,add_tsub_cancel_of_le hst] using h
  have hpairs : iIndepFun (fun i ω => (inc i ω,past i ω)) P := by
    exact hInd.comp (fun _ (f : Time → ℝ) => (f t-f s,fun u : Iic s => f u.val))
      (fun _ => ((measurable_pi_apply t).sub (measurable_pi_apply s)).prodMk
        (Measurable.of_eval fun u : Iic s => measurable_pi_apply u.val))
  have hvec := indepFun_vectors_of_indep_coordinate_pairs P inc past him hpm hpairs hscalar
  have hIncm : Measurable (fun ω i => inc i ω) := Measurable.of_eval him
  have hPastm : Measurable (fun ω i => past i ω) := Measurable.of_eval hpm
  let pairRead (z : ι → Time → ℝ) :=
    ((fun i => z i t-z i s),fun i (u : Iic s) => z i u.val)
  have hRead : Measurable pairRead :=
    (Measurable.of_eval fun i => ((measurable_pi_apply t).comp (measurable_pi_apply i)).sub
      ((measurable_pi_apply s).comp (measurable_pi_apply i))).prodMk
      (Measurable.of_eval fun i => Measurable.of_eval fun u =>
        (measurable_pi_apply u.val).comp (measurable_pi_apply i))
  have hPair : IndepFun (fun ω => ((fun i => inc i ω),fun i => past i ω)) V P :=
    hFresh.symm.comp hRead measurable_id
  have hEnlarged := indepFun_pair_of_indep_blocks P _ _ V hIncm hPastm hV hvec hPair
  apply indep_of_indep_of_le_right hEnlarged
  refine sup_le ?_ (MeasurableSpace.comap_le_comap_of_eq_comp _ measurable_snd rfl)
  apply iSup_le
  intro u
  have hm : Measurable (fun p : (ι → Iic s → ℝ) × C => fun i => p.1 i u) :=
    Measurable.of_eval fun i => (measurable_pi_apply u).comp
      ((measurable_pi_apply i).comp measurable_fst)
  exact MeasurableSpace.comap_le_comap_of_eq_comp _ hm rfl

/-- The exact pair-joint increment input needed by finite-driver Itô holds
on the supplied half-array's original Brownian/initial-label filtration. -/
theorem halfArrayDriverFiltration_pair_increment_indep
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Time → Ω → HalfArray n) (Z : Ω → HalfArray n)
    (hW : ∀ t, Measurable (W t)) (hZ : Measurable Z)
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (i j : Particle n) {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω =>
      (W t ω i.1 i.2-W s ω i.1 i.2,W t ω j.1 j.2-W s ω j.1 j.2)) inferInstance)
      (halfArrayDriverFiltration W Z hW hZ s) P := by
  let flat (t : Time) (ω : Ω) (i : Particle n) := W t ω i.1 i.2
  have hFlat (t : Time) : Measurable (flat t) := Measurable.of_eval fun j =>
    (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp (hW t))
  let reorder (f : Time → HalfArray n) (j : Particle n) (t : Time) := f t j.1 j.2
  have hReorder : Measurable reorder := Measurable.of_eval fun j =>
    Measurable.of_eval fun t => (measurable_pi_apply j.2).comp
      ((measurable_pi_apply j.1).comp (measurable_pi_apply t))
  have hind := brownianRow_vector_increment_indep_enlarged_past flat hFlat hB hInd Z hZ
    (hFresh.comp measurable_id hReorder) hst
  have hPair : Indep (MeasurableSpace.comap (fun ω =>
      (W t ω i.1 i.2-W s ω i.1 i.2,W t ω j.1 j.2-W s ω j.1 j.2)) inferInstance)
      (naturalPast flat s ⊔ MeasurableSpace.comap Z inferInstance) P := by
    apply indep_of_indep_of_le_left hind
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun v : Particle n → ℝ => (v i,v j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) rfl
  apply indep_of_indep_of_le_right hPair
  change naturalPast W s ⊔ MeasurableSpace.comap Z inferInstance ≤
    naturalPast flat s ⊔ MeasurableSpace.comap Z inferInstance
  refine sup_le_sup_right ?_ _
  apply iSup_le
  intro u
  let unflat (v : Particle n → ℝ) (k : Level n) (i : Fin (rowWidth k)) := v ⟨k,i⟩
  have hUnflat : Measurable unflat := Measurable.of_eval fun k =>
    Measurable.of_eval fun i => measurable_pi_apply (⟨k,i⟩ : Particle n)
  exact (MeasurableSpace.comap_le_comap_of_eq_comp unflat hUnflat
    (show W u.val = unflat ∘ flat u.val from rfl)).trans
    (le_iSup (fun r : Iic s => MeasurableSpace.comap (flat r.val) inferInstance) u)

end MatrixBMDrift
