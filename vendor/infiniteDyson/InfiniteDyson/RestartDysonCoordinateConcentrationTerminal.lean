module

public import InfiniteDyson.RestartDysonCoordinateConcentrationDynkin

/-! Terminal removal for the stopped exponential backward-test estimate,
used in the dimension-free coordinate concentration proof. -/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions InterlacingDiffusions.Analysis
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InfiniteDyson
noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}

/-- Bounded upper Dynkin tests pass to the genuine terminal trace. -/
theorem FiniteDysonSolution.integral_c12_terminal_le_initial
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : Time} (hT : 0 < T)
    {f : ℝ → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    (J : C12JetsOn (Iio (T:ℝ) ×ˢ strictChamber n) f)
    (hf : Measurable (uncurry f)) (hg : Measurable g)
    (hgen : ∀ r y, (r,y) ∈ Iio (T:ℝ) ×ˢ strictChamber n → finiteDysonBackwardGenerator J β r y ≤ 0)
    (D : ℝ) (hD : ∀ r : Time, ∀ y, ((r:ℝ),y) ∈ Iio (T:ℝ) ×ˢ strictChamber n → ‖f r y‖ ≤ D)
    (htrace : ∀ y ∈ strictChamber n, Tendsto (uncurry f)
      (𝓝[Iio (T:ℝ) ×ˢ strictChamber n] ((T:ℝ),y)) (𝓝 (g y)))
    (c : ℝ) (h0 : ∀ᵐ ω ∂P, f 0 (fun i => X (e i) 0 ω) = c) :
    (∫ ω, g (fun i => X (e i) T ω) ∂P) ≤ c := by
  let Y (r : Time) (ω : Ω) (i : Fin n) := X (e i) r ω
  let v (r : Time) (ω : Ω) := f r (Y r ω)
  let w (ω : Ω) := g (Y T ω)
  have hYa : Adapted ℱ Y := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval (fun i => hX.1 _ (e i).property t)
  have hvm : Adapted ℱ v := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact hf.comp (measurable_const.prodMk (hYa t))
  have hvalid : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t, Y t ω ∈ strictChamber n := by
    filter_upwards [hX.2] with ω hx
    exact ⟨continuous_pi (fun i => hx.1 _ (e i).property),
      fun t i j hij => hx.2.1 t _ _ (e i).property (e j).property (e.strictMono hij)⟩
  let l : Filter Time := 𝓝[Ico 0 T] T
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ico hT.ne]; exact ⟨hT.le,le_rfl⟩)
  have htimes : ∀ᶠ t in l, t ∈ Ico 0 T := self_mem_nhdsWithin
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun t => v t ω) l (𝓝 (w ω)) := by
    filter_upwards [hvalid] with ω hω
    have hc : Continuous (fun t : Time => ((t:ℝ),Y t ω)) := NNReal.continuous_coe.prodMk hω.1
    have htend : Tendsto (fun t : Time => ((t:ℝ),Y t ω)) l
        (𝓝[Iio (T:ℝ) ×ˢ strictChamber n] ((T:ℝ),Y T ω)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(hc.continuousAt (x := T)).mono_left nhdsWithin_le_nhds,?_⟩
      exact htimes.mono (fun t ht => ⟨by exact_mod_cast ht.2,hω.2 t⟩)
    exact (htrace _ (hω.2 T)).comp htend
  have hlim : Tendsto (fun t => ∫ ω, v t ω ∂P) l (𝓝 (∫ ω, w ω ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    · exact Eventually.of_forall (fun t => ((hvm t).mono (ℱ.le t) le_rfl).aestronglyMeasurable)
    · apply htimes.mono
      intro t ht
      exact hvalid.mono (fun ω hω => hD t _ ⟨by exact_mod_cast ht.2,hω.2 t⟩)
    · exact integrable_const D
    · exact hconv
  apply le_of_tendsto hlim
  apply htimes.mono
  intro t ht
  exact hX.integral_c12_before_terminal_le_initial hB e J hf hgen t
    (by exact_mod_cast ht.2) D hD c h0

end
end InfiniteDyson
