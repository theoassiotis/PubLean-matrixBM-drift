module

public import InfiniteDyson.DenseSaddleFiniteHeatBridgeNative
public import InfiniteDyson.FiniteDysonEntranceLaw
public import InfiniteDyson.RestartSymmetricDensityFinite

/-! Exact natural-data kernel identification for the literal paired finite
source row of Assiotis–Li arXiv:2609.26386v1, §5. The bridge uses the
preserved pointwise finite natural-data kernel theorem, rather than any
identification of determinantal laws. Optional origin and empty paired
rows retain their literal finite-index expressions. -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators
namespace InfiniteDyson
noncomputable section

/-- Arbitrary injective finite tuples enter the exact preserved natural
kernel theorem through their actual common integer labels. No sorted tuple
or law identification is needed. -/
theorem ExtendedInitial.extendedKernel_eq_finiteGaussianHeatDualKernel_of_tuple
    {b : ℝ} (w : ExtendedInitial b) (ζ : Configuration) (hNat : NaturalData ζ w)
    {n : ℕ} (z : Fin n → ℝ)
    (hmass : ζ.mass = (Configuration.ofTuple z).mass) (hz : Function.Injective z)
    (s t : ℝ≥0) (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    extendedKernel w s x t y = finiteGaussianHeatDualKernel z s x t y := by
  classical
  let I := finiteEntranceLabels n
  let f : Fin n → I := fun i => ⟨finiteEntranceLabelEmbedding n i,
    Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact (finiteEntranceLabelEmbedding n).injective (congrArg Subtype.val hij)
    · intro j
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp j.property
      exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective f hf
  have hrow (i : Fin n) : finiteEntranceRow z (e i) = z i := finiteEntranceRow_apply z i
  have hmass' : ζ.mass = countingMeasure I (finiteEntranceRow z) :=
    hmass.trans (finiteEntranceRow_countingMeasure z).symm
  have hrowInj : Set.InjOn (finiteEntranceRow z) (I:Set ℤ) := by
    intro i hi j hj hij
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    obtain ⟨l,hl⟩ := e.surjective ⟨j,hj⟩
    have hke : (e k : ℤ)=i := congrArg Subtype.val hk
    have hle : (e l : ℤ)=j := congrArg Subtype.val hl
    have hkl : k=l := hz (by rw [← hrow k,← hrow l,hke,hle]; exact hij)
    exact hke.symm.trans ((congrArg (fun k => (e k:ℤ)) hkl).trans hle)
  have heq := w.extendedKernel_eq_finiteGaussianHeatDualKernel_of_naturalData ζ hNat I
    (finiteEntranceRow z) hmass' hrowInj e s t hs ht x y
  simpa only [show (fun i => finiteEntranceRow z (e i)) = z from funext hrow] using heq

/-- Actual kernel equality for any enumeration of the shared native pole
index. Positive and negative roots and the optional central atom are retained. -/
theorem ExtendedInitial.extendedKernel_eq_denseSaddleNativeHeatDualKernel
    {b : ℝ} (w : ExtendedInitial b) (ζ : Configuration) (hNat : NaturalData ζ w)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ)
    (hmass : ζ.mass = denseRootsWithOrigin a origin N)
    {n : ℕ} (e : Fin n ≃ denseSaddleNativePoleIndex origin N)
    (s t : ℝ≥0) (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    extendedKernel w s x t y =
      finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i)) s x t y := by
  apply w.extendedKernel_eq_finiteGaussianHeatDualKernel_of_tuple ζ hNat _
    (hmass.trans (configuration_ofTuple_mass_denseSaddleNativePoleNode a origin N e).symm)
    ((denseSaddleNativePoleNode_injective ha origin N).comp e.injective) s t hs ht x y

/-- Literal real-time diagonal equality, before contour or residue manipulation. -/
theorem ExtendedInitial.diagonal_eq_denseSaddleNativeHeatDualKernel
    {b : ℝ} (w : ExtendedInitial b) (ζ : Configuration) (hNat : NaturalData ζ w)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ)
    (hmass : ζ.mass = denseRootsWithOrigin a origin N)
    {n : ℕ} (e : Fin n ≃ denseSaddleNativePoleIndex origin N)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    extendedKernel w t x t x = finiteGaussianHeatDualKernel
      (fun i => denseSaddleNativePoleNode a origin N (e i)) t.toNNReal x t.toNNReal x := by
  simpa only [Real.coe_toNNReal t ht.le] using
    w.extendedKernel_eq_denseSaddleNativeHeatDualKernel ζ hNat ha origin N hmass e
      t.toNNReal t.toNNReal (ne_of_gt (Real.toNNReal_pos.mpr ht))
      (ne_of_gt (Real.toNNReal_pos.mpr ht)) x x

/-- Exact native diagonal as the arbitrary-right-line finite pole sum. -/
theorem ExtendedInitial.diagonal_eq_denseSaddleNative_vertical_pairs
    {b : ℝ} (w : ExtendedInitial b) (ζ : Configuration) (hNat : NaturalData ζ w)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ)
    (hmass : ζ.mass = denseRootsWithOrigin a origin N)
    {n : ℕ} (e : Fin n ≃ denseSaddleNativePoleIndex origin N)
    {t : ℝ} (ht : 0 < t) (x B : ℝ) :
    extendedKernel w t x t x = (((2*Real.pi*t:ℝ):ℂ))⁻¹ *
      ∑ i : denseSaddleNativePoleIndex origin N,
        Complex.exp (-(((x-denseSaddleNativePoleNode a origin N i:ℝ):ℂ)^2)/(2*(t:ℂ))) *
          ∫ s : ℝ, Complex.exp (((B:ℂ)+Complex.I*(s:ℂ)-x)^2/(2*(t:ℂ))) *
            finiteLagrangeWeight Finset.univ (fun j => (denseSaddleNativePoleNode a origin N j:ℂ)) i
              ((B:ℂ)+Complex.I*(s:ℂ)) := by
  rw [w.diagonal_eq_denseSaddleNativeHeatDualKernel ζ hNat ha origin N hmass e ht x]
  exact finiteGaussianHeatDualKernel_diagonal_vertical_pairs a origin N e ht x B

/-- The exact native diagonal with the finite pole sum inside its absolutely
convergent vertical integral, ready for the finite contour cover theorem. -/
theorem ExtendedInitial.diagonal_eq_denseSaddleNative_vertical_integral_sum
    {b : ℝ} (w : ExtendedInitial b) (ζ : Configuration) (hNat : NaturalData ζ w)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ)
    (hmass : ζ.mass = denseRootsWithOrigin a origin N)
    {n : ℕ} (e : Fin n ≃ denseSaddleNativePoleIndex origin N)
    {t : ℝ} (ht : 0 < t) (x B : ℝ) :
    extendedKernel w t x t x = (((2*Real.pi*t:ℝ):ℂ))⁻¹ *
      ∫ s : ℝ, Complex.exp (((B:ℂ)+Complex.I*(s:ℂ)-x)^2/(2*(t:ℂ))) *
        ∑ i : denseSaddleNativePoleIndex origin N,
          Complex.exp (-(((x-denseSaddleNativePoleNode a origin N i:ℝ):ℂ)^2)/(2*(t:ℂ))) *
            finiteLagrangeWeight Finset.univ (fun j => (denseSaddleNativePoleNode a origin N j:ℂ)) i
              ((B:ℂ)+Complex.I*(s:ℂ)) := by
  rw [w.diagonal_eq_denseSaddleNativeHeatDualKernel ζ hNat ha origin N hmass e ht x]
  simpa only [denseSaddleVerticalGaussian,Real.coe_toNNReal t ht.le] using
    finiteGaussianHeatDualKernel_diagonal_vertical_integral_sum e
      (denseSaddleNativePoleNode a origin N) t.toNNReal (ne_of_gt (Real.toNNReal_pos.mpr ht)) x B

/-- The literal optional-origin paired finite measure is symmetric. -/
theorem denseRootsWithOrigin_map_neg (a : ℕ → ℝ) (origin : Bool) (N : ℕ) :
    (denseRootsWithOrigin a origin N).map (fun x : ℝ => -x) = denseRootsWithOrigin a origin N := by
  ext A hA
  have hm : Measurable (fun x : ℝ => -x) := continuous_neg.measurable
  have hd (x : ℝ) : Measure.dirac x ((fun y : ℝ => -y) ⁻¹' A) = Measure.dirac (-x) A := by
    rw [← Measure.map_apply hm hA,Measure.map_dirac' hm]
  have hz : (if origin then Measure.dirac (0:ℝ) else 0) ((fun x : ℝ => -x) ⁻¹' A) =
      (if origin then Measure.dirac (0:ℝ) else 0) A := by
    cases origin
    · rfl
    · simp only [↓reduceIte,hd,neg_zero]
  rw [Measure.map_apply hm hA,denseRootsWithOrigin,Measure.add_apply,Measure.add_apply,hz]
  congr 1
  simp only [densePairRoots,Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Measure.add_apply,Measure.add_apply,hd,hd,neg_neg,add_comm]

/-- Exact evenness of the actual natural diagonal for every real point,
including the origin, with both choices of the central atom. -/
theorem ExtendedInitial.diagonal_even_of_denseSaddleNative_naturalData
    {b : ℝ} (w : ExtendedInitial b) (ζ : Configuration) (hNat : NaturalData ζ w)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ)
    (hmass : ζ.mass = denseRootsWithOrigin a origin N) {t : ℝ} (ht : 0 < t) :
    ∀ x : ℝ, extendedKernel w t (-x) t (-x) = extendedKernel w t x t x := by
  let e := (Fintype.equivFin (denseSaddleNativePoleIndex origin N)).symm
  let z := fun i => denseSaddleNativePoleNode a origin N (e i)
  have htuple : Configuration.ofTuple z = ζ := by
    apply Configuration.ext_mass
    exact (configuration_ofTuple_mass_denseSaddleNativePoleNode a origin N e).trans hmass.symm
  have hsimple : ζ.Simple := by
    rw [← htuple]
    exact Configuration.simple_ofTuple_of_injective
      ((denseSaddleNativePoleNode_injective ha origin N).comp e.injective)
  have hfin : IsFiniteMeasure ζ.mass := by
    refine ⟨?_⟩
    rw [hmass,denseRootsWithOrigin_apply_univ]
    cases origin <;> simp <;> finiteness
  apply w.diagonal_even_of_finite_symmetric_naturalData ζ hNat hfin hsimple _ ht
  rw [hmass,denseRootsWithOrigin_map_neg]

end
end InfiniteDyson
