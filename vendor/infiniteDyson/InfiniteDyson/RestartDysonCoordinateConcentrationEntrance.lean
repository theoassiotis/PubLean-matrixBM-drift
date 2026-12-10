module

public import InfiniteDyson.RestartDysonCoordinateConcentrationIntegrability
public import InfiniteDyson.FiniteDysonEntranceLimits

/-! The same dimension-free Gaussian coordinate bound survives the genuine
common-driver entrance from arbitrary repeated deterministic roots. -/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped ENNReal NNReal Topology BigOperators
namespace InfiniteDyson
noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time m} {B : Particles Ω} {I : Finset ℤ} {x : ℤ → ℝ}
    {xN : ℕ → ℤ → ℝ} {XN : ℕ → Particles Ω} {n : ℕ}

/-- Contraction supplies a common integrable dominating function for every
strict entrance approximation and its genuine labelled limit. -/
theorem finiteLabelEntrance_coordinate_domination
    (hB : BrownianFamily P ℱ B)
    (hN : ∀ N, FiniteDysonSolution P ℱ B 2 I (xN N) (XN N))
    (horder : ∀ N, StrictMonoOn (xN N) (↑I:Set ℤ))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i)))
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T) (j : Fin n) :
    ∃ g : Ω → ℝ, Integrable g P ∧ ∀ᵐ ω ∂P,
      (∀ N, |XN N (e j) T ω| ≤ g ω) ∧ |finiteLabelEntrance I x XN (e j) T ω| ≤ g ω := by
  let d : ℕ → ℝ := fun N => Real.sqrt (∑ i ∈ I, (xN N i-xN 0 i)^2)
  have hd : Tendsto d atTop (𝓝 (Real.sqrt (∑ i ∈ I, (x i-xN 0 i)^2))) := by
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_finsetSum I (fun i hi => ((hx i hi).sub_const _).pow 2))
  obtain ⟨D,hD⟩ := hd.bddAbove_range
  have hdD (N : ℕ) : d N ≤ D := hD (mem_range_self N)
  let g : Ω → ℝ := fun ω => |XN 0 (e j) T ω|+D
  have hgi : Integrable g P :=
    ((hN 0).integrable_coordinate_of_strict_start hB e hT (horder 0) j).abs.add (integrable_const D)
  have hcontract : ∀ᵐ ω ∂P, ∀ N, |XN N (e j) T ω-XN 0 (e j) T ω| ≤ d N := by
    apply ae_all_iff.mpr
    intro N
    filter_upwards [(hN N).pathwise_coordinate_contract (by norm_num : (0:ℝ) ≤ 2) (hN 0)] with ω hω
    have hh := hω T (e j)
    change |XN N (e j) T ω-XN 0 (e j) T ω| ≤ Real.sqrt (∑ i : I, (xN N i-xN 0 i)^2) at hh
    rw [Finset.sum_coe_sort I (fun i : ℤ => (xN N i-xN 0 i)^2)] at hh
    exact hh
  refine ⟨g,hgi,?_⟩
  filter_upwards [hcontract,ae_finiteLabelEntrance_uniform (by norm_num : (0:ℝ) ≤ 2) hN hx]
    with ω hc hl
  have hb (N : ℕ) : |XN N (e j) T ω| ≤ g ω := by
    have ht := (abs_sub_le (XN N (e j) T ω) (XN 0 (e j) T ω) 0)
    simp only [sub_zero] at ht
    exact ht.trans (by dsimp [g]; linarith [hc N,hdD N])
  exact ⟨hb,le_of_tendsto ((hl (e j) (e j).property).1.tendsto_at T).abs (Eventually.of_forall hb)⟩

/-- The genuine finite entrance from repeated roots has the same centered
coordinate MGF parameter `T` as every strict approximating dynamics. -/
theorem finiteLabelEntrance_coordinate_hasSubgaussianMGF
    (hB : BrownianFamily P ℱ B)
    (hN : ∀ N, FiniteDysonSolution P ℱ B 2 I (xN N) (XN N))
    (horder : ∀ N, StrictMonoOn (xN N) (↑I:Set ℤ))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i)))
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T) (j : Fin n) :
    HasSubgaussianMGF (fun ω => finiteLabelEntrance I x XN (e j) T ω-
      ∫ ω, finiteLabelEntrance I x XN (e j) T ω ∂P) T P := by
  obtain ⟨g,hgi,hg⟩ := finiteLabelEntrance_coordinate_domination hB hN horder hx e hT j
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => XN N (e j) T ω) atTop
      (𝓝 (finiteLabelEntrance I x XN (e j) T ω)) :=
    (ae_finiteLabelEntrance_uniform (by norm_num : (0:ℝ) ≤ 2) hN hx).mono
      (fun ω hω => (hω (e j) (e j).property).1.tendsto_at T)
  have hmean : Tendsto (fun N => ∫ ω, XN N (e j) T ω ∂P) atTop
      (𝓝 (∫ ω, finiteLabelEntrance I x XN (e j) T ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence g
    · exact fun N => ((hN N).integrable_coordinate_of_strict_start hB e hT (horder N) j).aestronglyMeasurable
    · exact hgi
    · exact fun N => hg.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω.1 N)
    · exact hlim
  have hm : Measurable (fun ω => finiteLabelEntrance I x XN (e j) T ω) :=
    (finiteLabelEntrance_adapted hN (e j) T).mono (ℱ.le T) le_rfl
  apply concentration_hasSubgaussianMGF_of_ae_tendsto
    (fun N => (hN N).coordinate_hasSubgaussianMGF_of_strict_start hB e hT (horder N) j)
    ((hm.sub_const _).aemeasurable)
  exact hlim.mono (fun ω hω => hω.sub hmean)

/-- The ordered-coordinate source tail estimate, including genuine
entrance from repeated roots, with universal `c=2`. -/
theorem finiteLabelEntrance_coordinate_gaussian_tail
    (hB : BrownianFamily P ℱ B)
    (hN : ∀ N, FiniteDysonSolution P ℱ B 2 I (xN N) (XN N))
    (horder : ∀ N, StrictMonoOn (xN N) (↑I:Set ℤ))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i)))
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T) (j : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | r ≤ |finiteLabelEntrance I x XN (e j) T ω-
      ∫ ω, finiteLabelEntrance I x XN (e j) T ω ∂P|} ≤
      ENNReal.ofReal (2*Real.exp (-(r^2)/(2*(T:ℝ)))) := by
  let Z : Ω → ℝ := fun ω => finiteLabelEntrance I x XN (e j) T ω-
    ∫ ω, finiteLabelEntrance I x XN (e j) T ω ∂P
  have hsg : HasSubgaussianMGF Z T P := finiteLabelEntrance_coordinate_hasSubgaussianMGF hB hN horder hx e hT j
  have hp : P {ω | r ≤ Z ω} ≤ ENNReal.ofReal (Real.exp (-(r^2)/(2*(T:ℝ)))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hsg.measure_ge_le hr)
  have hm : P {ω | r ≤ -Z ω} ≤ ENNReal.ofReal (Real.exp (-(r^2)/(2*(T:ℝ)))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hsg.neg.measure_ge_le hr)
  have hs : {ω | r ≤ |Z ω|} ⊆ {ω | r ≤ Z ω} ∪ {ω | r ≤ -Z ω} := by
    intro ω hω
    change r ≤ Z ω ∨ r ≤ -Z ω
    exact le_abs.mp hω
  apply (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add hp hm).trans_eq ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  congr 1
  ring

/-- Entrance coordinate means in (6.6) are ordinary integrals. -/
theorem finiteLabelEntrance_integrable_coordinate
    (hB : BrownianFamily P ℱ B)
    (hN : ∀ N, FiniteDysonSolution P ℱ B 2 I (xN N) (XN N))
    (horder : ∀ N, StrictMonoOn (xN N) (↑I:Set ℤ))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i)))
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T) (j : Fin n) :
    Integrable (fun ω => finiteLabelEntrance I x XN (e j) T ω) P := by
  obtain ⟨g,hgi,hg⟩ := finiteLabelEntrance_coordinate_domination hB hN horder hx e hT j
  apply hgi.mono' ((finiteLabelEntrance_adapted hN (e j) T).mono (ℱ.le T) le_rfl).aestronglyMeasurable
  exact hg.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω.2)

/-- The limiting repeated-start row retains the increasing order of all
strict approximations, on one event for every time. -/
theorem ae_finiteLabelEntrance_ordered
    (hN : ∀ N, FiniteDysonSolution P ℱ B 2 I (xN N) (XN N))
    (hx : ∀ i ∈ I, Tendsto (fun N => xN N i) atTop (𝓝 (x i))) (e : Fin n ≃o I) :
    ∀ᵐ ω ∂P, ∀ T : Time, Monotone (fun j => finiteLabelEntrance I x XN (e j) T ω) := by
  filter_upwards [ae_finiteLabelEntrance_uniform (by norm_num : (0:ℝ) ≤ 2) hN hx,
    ae_all_iff.mpr (fun N => (hN N).2)] with ω hl hs T i j hij
  apply le_of_tendsto_of_tendsto'
    ((hl (e i) (e i).property).1.tendsto_at T) ((hl (e j) (e j).property).1.tendsto_at T)
  intro N
  rcases lt_or_eq_of_le hij with hh | rfl
  · exact (hs N).2.1 T _ _ (e i).property (e j).property (e.strictMono hh) |>.le
  · exact le_rfl

end
end InfiniteDyson
