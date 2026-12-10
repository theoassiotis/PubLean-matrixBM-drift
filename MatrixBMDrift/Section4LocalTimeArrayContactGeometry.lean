module
public import MatrixBMDrift.Section4LocalTimeArrayContactStep

/-! Boundary geometry and absent-wall bases for regulator contact induction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

lemma lowerNeighbor_particle_exists {n : ℕ} (j : Particle n) (v : ℕ × ℕ)
    (hv : lowerNeighbor j = some v) :
    ∃ i : Particle n, v=(i.1.val,i.2.val) ∧ i.1.val < j.1.val := by
  rcases j with ⟨⟨r,hr⟩,⟨c,hc⟩⟩
  change c < (r+2)/2 at hc
  change (if r=0 then none else if r%2=1 then some (r-1,c)
    else if c=0 then none else some (r-1,c-1)) = some v at hv
  by_cases h0 : r=0
  · simp [h0] at hv
  by_cases hodd : r%2=1
  · simp only [ite_eq_right h0,ite_eq_left hodd,Option.some.injEq] at hv
    subst v
    refine ⟨⟨⟨r-1,by omega⟩,⟨c,?_⟩⟩,rfl,by dsimp; omega⟩
    change c < (r-1+2)/2
    omega
  · by_cases hc0 : c=0
    · simp [h0,hodd,hc0] at hv
    · simp only [ite_eq_right h0,ite_eq_right hodd,ite_eq_right hc0,Option.some.injEq] at hv
      subst v
      refine ⟨⟨⟨r-1,by omega⟩,⟨c-1,?_⟩⟩,rfl,by dsimp; omega⟩
      change c-1 < (r-1+2)/2
      omega

lemma upperNeighbor_particle_exists {n : ℕ} (j : Particle n) (v : ℕ × ℕ)
    (hv : upperNeighbor j = some v) :
    ∃ i : Particle n, v=(i.1.val,i.2.val) ∧ i.1.val < j.1.val := by
  rcases j with ⟨⟨r,hr⟩,⟨c,hc⟩⟩
  change c < (r+2)/2 at hc
  change (if r=0 then none else if r%2=1 then
      if c+1<(r+2)/2 then some (r-1,c+1) else none
    else if c+1<(r+2)/2 then some (r-1,c) else none) = some v at hv
  by_cases h0 : r=0
  · simp [h0] at hv
  by_cases hodd : r%2=1
  · by_cases hw : c+1<(r+2)/2
    · simp only [ite_eq_right h0,ite_eq_left hodd,ite_eq_left hw,Option.some.injEq] at hv
      subst v
      refine ⟨⟨⟨r-1,by omega⟩,⟨c+1,?_⟩⟩,rfl,by dsimp; omega⟩
      change c+1 < (r-1+2)/2
      omega
    · simp only [ite_eq_right h0,ite_eq_left hodd,ite_eq_right hw] at hv
      cases hv
  · by_cases hw : c+1<(r+2)/2
    · simp only [ite_eq_right h0,ite_eq_right hodd,ite_eq_left hw,Option.some.injEq] at hv
      subst v
      refine ⟨⟨⟨r-1,by omega⟩,⟨c,?_⟩⟩,rfl,by dsimp; omega⟩
      change c < (r-1+2)/2
      omega
    · simp only [ite_eq_right h0,ite_eq_right hodd,ite_eq_right hw] at hv
      cases hv

lemma IsReflectedHalfArray.lower_regulator_eq_zero_of_noNeighbor
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (j : Particle n)
    (hN : lowerNeighbor j=none) : ∀ᵐ ω ∂P, localTimeArrayRegulator L j ω=0 := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
  apply StieltjesFunction.ext
  intro t
  rw [localTimeArrayRegulator_apply L j ω (hp.2.2 j).1.2.1 (hp.2.2 j).1.2.2.1]
  exact (hp.2.2 j).1.2.2.2.1 (by simp [hN]) t

lemma IsReflectedHalfArray.upper_regulator_eq_zero_of_noNeighbor
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (j : Particle n)
    (hN : upperNeighbor j=none) : ∀ᵐ ω ∂P, localTimeArrayRegulator U j ω=0 := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
  apply StieltjesFunction.ext
  intro t
  rw [localTimeArrayRegulator_apply U j ω (hp.2.2 j).2.2.1 (hp.2.2 j).2.2.2.1]
  exact (hp.2.2 j).2.2.2.2.1 (by simp [hN]) t

end MatrixBMDrift
