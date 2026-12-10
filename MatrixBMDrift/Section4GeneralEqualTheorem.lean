module

public import MatrixBMDrift.Section4GeneralEqualSupplied

 

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace MatrixBMDrift

private theorem probabilityMeasure_eq_of_subsingleton {E : Type*} [MeasurableSpace E]
    [Subsingleton E] (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext A hA
  by_cases h : A.Nonempty
  · obtain ⟨x,hx⟩ := h
    have he : A = univ := eq_univ_iff_forall.mpr fun y => (Subsingleton.elim x y) ▸ hx
    simp [he]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

 
theorem proposition413 {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) : proposition413Statement (Ω := Ω) n := by
  intro D rate θ dualP h M P X Y W Kplus Kminus L hMprob hM hX hAut hDensity hInit hReflected
  let : IsProbabilityMeasure M := hMprob
  let : IsProbabilityMeasure P := hAut.1
  cases n with
  | succ n =>
    exact (h.proposition413_general_succ M hM P X Y W Kplus Kminus L
      hX hAut hDensity hInit hReflected).1
  | zero =>
    have hXY : X = Y := Subsingleton.elim _ _
    have hMarkovX : HasMarkovLaw P X L := hAut.mono fun _ => le_sup_left
    have hMarkovY : HasMarkovLaw P Y L := hXY ▸ hMarkovX
    have hden : HasInteriorDensity L (dualConditionedDensity D dualP rate θ) := by
      intro x hx t ht
      apply (hDensity x hx t ht).congr_ae
      apply ae_of_all
      intro y
      simp [generalConditionedDensity,determinantH,dualConditionedDensity,dualWeight]
    refine ⟨L,hden,hMarkovY,?_,?_,?_⟩
    · exact probabilityMeasure_eq_of_subsingleton _ _
    · exact ae_of_all _ fun ω t => by
        constructor
        · intro i
          exact Fin.elim0 i
        · intro i
          exact Fin.elim0 i
    · intro T
      have he : (fun ω => (X T ω,Y T ω)) = fun ω => (X 0 ω,Y 0 ω) := Subsingleton.elim _ _
      have hMT : M.bind (L.kernel T) = M := by
        let := L.isMarkov T
        exact probabilityMeasure_eq_of_subsingleton _ _
      rw [he,hMT]
      exact hInit

end MatrixBMDrift
