module

public import InfiniteDyson.TsaiForcedGapExistence
public import InfiniteDyson.TsaiGapCompression

/-! One adapted step in the decreasing iteration (2.8b) of Tsai,
arXiv:1405.6692v3, with the surrounding gaps supplied by the previous iterate. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

private theorem UniformGapLowerDensity.continuous_tsaiGapCompression_uncurry
    {ρ : ℝ} {z : Time → ℤ → ℝ} (hD : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hzc : ∀ j, Continuous (fun t => z t j)) (i : ℤ) :
    Continuous (fun p : Time × ℝ => tsaiGapCompression i (max p.2 0) (z p.1)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := p.1 + 1
  obtain ⟨L,hL,hLip⟩ := hD.exists_tsaiGapCompressionLipschitzOn hρ hz hzc i T
  have hcont : ContinuousOn (fun p : Time × ℝ => tsaiGapCompression i (max p.2 0) (z p.1))
      (Iic T ×ˢ (univ : Set ℝ)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ ⟨L,hL⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro y _ y' _
      simp only [Real.dist_eq]
      exact (hLip t ht (max y 0) (max y' 0) (le_max_right _ _) (le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs y y' 0) hL)
    · intro y _
      exact (hD.continuous_tsaiGapCompression hρ hz hzc (fun _ => le_max_right y 0)
        continuous_const i).continuousOn
  have hT : p.1 < T := lt_add_of_pos_right _ zero_lt_one
  exact hcont.continuousAt (prod_mem_nhds (Iic_mem_nhds hT) (univ_mem : (univ : Set ℝ) ∈ 𝓝 p.2))

/-- Construct the next positive continuous iterate at every integer label
on the given Brownian space. -/
theorem exists_tsai_paddedGapStep
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Z : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (a : ℤ → ℝ) (ha : ∀ i, 0 < a i)
    (ρ : ℝ) (hρ : 0 < ρ) (hZa : ∀ i, StronglyAdapted F (Z i))
    (hZ : ∀ᵐ ω ∂P, (∀ i, Continuous (fun t => Z i t ω)) ∧
      (∀ t i, 0 < Z i t ω) ∧ UniformGapLowerDensity ρ (fun t i => Z i t ω)) :
    ∃ Y : Particles Ω, (∀ i, StronglyAdapted F (Y i)) ∧
      ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => Y i t ω) ∧ (∀ t, 0 < Y i t ω) ∧
        TsaiForcedGapEquation β (a i) (fun t => B (i+1) t ω - B i t ω)
          (fun t => Y i t ω) (fun y t => tsaiGapCompression i y (fun j => Z j t ω)) := by
  classical
  let C (i : ℤ) (ω : Ω) (p : Time × ℝ) := tsaiGapCompression i (max p.2 0) (fun j => Z j p.1 ω)
  have hCa (i : ℤ) (Y : Time → Ω → ℝ) (hY : StronglyAdapted F Y) :
      StronglyAdapted F (fun t ω => C i ω (t,Y t ω)) := fun t =>
    (@measurable_tsaiGapCompression Ω (F t) _ _ ((hY t).measurable.max measurable_const)
      (fun j => (hZa j t).measurable) i).stronglyMeasurable
  have hCc (i : ℤ) : ∀ᵐ ω ∂P, Continuous (C i ω) :=
    hZ.mono fun ω hz => hz.2.2.continuous_tsaiGapCompression_uncurry hρ hz.2.1 hz.1 i
  have hL (i : ℤ) : ∀ᵐ ω ∂P, ∀ T : Time, ∃ L : ℝ≥0, ∀ t ≤ T,
      LipschitzWith L (fun x => C i ω (t,x)) := by
    filter_upwards [hZ] with ω hz
    intro T
    obtain ⟨L,hL,hLip⟩ := hz.2.2.exists_tsaiGapCompressionLipschitzOn hρ hz.2.1 hz.1 i T
    refine ⟨⟨L,hL⟩,fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Real.dist_eq, C]
    exact (hLip t ht (max x 0) (max y 0) (le_max_right _ _) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y 0) hL)
  have hMono (i : ℤ) : ∀ᵐ ω ∂P, ∀ t, Monotone (fun x => C i ω (t,x)) := by
    filter_upwards [hZ] with ω hz
    intro t x y hxy
    exact tsaiGapCompression_monotoneOn (fun j => (hz.2.1 t j).le)
      (hz.2.2.summable_tsaiGapCompressionKernel hρ hz.2.1 hz.1 i t) (le_max_right _ _)
      (le_max_right _ _) (max_le_max_right 0 hxy)
  have hZero (i : ℤ) : ∀ᵐ ω ∂P, ∀ t, C i ω (t,0) = 0 := by simp [C]
  have hE (i : ℤ) := exists_tsai_forcedGap hB i β hβ (a i) (ha i)
    (C i) (hCa i) (hCc i) (hL i) (hMono i) (hZero i)
  choose Y hYa hY using hE
  refine ⟨Y,hYa,?_⟩
  filter_upwards [ae_all_iff.mpr hY] with ω hω
  intro i
  obtain ⟨hc,hpos,he⟩ := hω i
  refine ⟨hc,hpos,?_⟩
  simpa only [TsaiForcedGapEquation,C,max_eq_left (hpos _).le] using he

end
end InfiniteDyson
