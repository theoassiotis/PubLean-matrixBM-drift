module

public import MatrixBMDrift.AppendixBMixedGridReference
public import MatrixBMDrift.AppendixBMarkedGridMarginal

/-! Continuous Eynard–Mehta for the actual deterministically started
conditioned diffusion on finite positive observation schedules. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Set Filter MeasureTheory ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- The mixed-time factorial density is a single extended determinant
against the original counting-times-Lebesgue reference, in every order.
The only version data are a Borel base density and its scalar semigroup
identities, both supplied by the actual scalar lifetime law below. -/
theorem expectedFactorialMeasure_conditionedTimeSlices_of_jointVersion {n m : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (hp : ∀ t, Measurable (Function.uncurry (D.p t)))
    (hCK : ChapmanKolmogorovOn D.interval D.p)
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (k : ℕ) :
    let P := cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let J := observationTimes dt (m+1)
    let τ := observationTimeEquiv dt hdt (m+1)
    let K := gridExtendedKernel D rate x (J:=J)
    (∀ᵐ z ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K z) ∧
      expectedFactorialMeasure (timeSliceConfigurationLaw P dt τ) J k =
        (spaceTimeReference J k).withDensity (fun z => ENNReal.ofReal (markedKernelDeterminant K z)) := by
  dsimp only
  classical
  let P := cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  let J := observationTimes dt (m+1)
  let τ := observationTimeEquiv dt hdt (m+1)
  let K := gridExtendedKernel D rate x (J:=J)
  let μ : Measure ℝ := volume.restrict D.interval
  let F := fullGridKernelDensity (n:=n) K
  let G := markedKernelDeterminant (k:=k) K
  have hm : Measurable G := measurable_markedKernelDeterminant_grid D rate x hD hr hp
  have hF : Measurable F := measurable_fullGridKernelDensity K
    (measurable_gridExtendedKernel D rate x hD hr hp)
  obtain ⟨hLaw, hi, hn⟩ := conditioned_timeSliceConfigurationLaw_fullGrid
    D rate x hD hAO hstrict hr hx hp dt hdt (m:=m)
  obtain ⟨Q, hQ, _⟩ := section3 n D rate hD hAO hstrict hr
  have hH := (hQ x hx).1.ne'
  have hadm (i : Fin n) := hD.2 _ (hr i)
  have hJ (a : J) : 0 < a.val := observationTimes_pos dt hdt a
  have hrec : MarkedScalarRecursion μ K n := by
    have h := markedScalarRecursion_of_product_on μ K D.interval
      (ae_restrict_mem D.isOpen_interval.measurableSet)
      (fun a => integral_gridExtendedKernel_diagonal D rate x hadm hx.1 hH a (hJ a))
      (fun s u _ t v _ a => integral_gridExtendedKernel_mul D rate x hadm hx.1 hH hCK hJ s a t u v)
    exact (markedScalarRecursion_decidableEq_irrel
      (inferInstance : LinearOrder J).toDecidableEq inferInstance μ K n).mp h
  have hslot (e : Fin k ↪ J × Fin n) :=
    gridSymmetricLaw_slot_marginal J μ K hrec F (fun _ => rfl) hi hn e
  have hzero (z : Fin k → J × ℝ) (hz : ∃ i, (z i).2 ∉ D.interval) : G z = 0 :=
    let ⟨i,hi⟩ := hz
    markedGridKernelDeterminant_eq_zero_of_exterior D rate x z i hi
  have hoverflow (z : Fin k → J × ℝ) (hz : ∃ a, n < gridMarkCount (fun i => (z i).1) a) :
      G z = 0 :=
    let ⟨a,ha⟩ := hz
    markedGridKernelDeterminant_eq_zero_of_overflow D rate x z a ha
  have hγ (γ : Fin k → J) : ∀ᵐ z ∂Measure.pi (fun _ : Fin k => μ),
      0 ≤ G (levelVectorInsertion γ z) := by
    by_cases h : ∃ e : Fin k ↪ J × Fin n, ∀ i, (e i).1 = γ i
    · obtain ⟨e,he⟩ := h
      have heq : (fun i => (e i).1) = γ := funext he
      have hneg := (hslot e).2.2
      rw [heq] at hneg
      exact hneg
    · obtain ⟨a,ha⟩ := exists_mark_overflow_of_no_slots γ n h
      have hcount : n < gridMarkCount γ a := by
        rw [gridMarkCount, Fintype.card_subtype]
        convert ha using 2
      apply Eventually.of_forall
      intro z
      exact (hoverflow _ ⟨a,hcount⟩).ge
  have hO (z : Fin k → J × ℝ) (hz : ∃ a, n < gridMarkCount (fun i => (z i).1) a) :
      ENNReal.ofReal (G z) = 0 := by rw [hoverflow z hz, ENNReal.ofReal_zero]
  have hDensity : expectedFactorialMeasure
      ((gridSymmetricLaw J μ F).map (finiteGridConfigurationPath J)) J k =
        (gridMarkedReference J k μ).withDensity (fun z => ENNReal.ofReal (G z)) :=
    expectedFactorialMeasure_finiteGrid_eq_withDensity J μ (gridSymmetricLaw J μ F)
      _ hm.ennreal_ofReal hO (fun e => (hslot e).1)
  refine ⟨ae_nonneg_spaceTimeReference_of_slices D.interval D.isOpen_interval.measurableSet
    G hm hzero hγ, ?_⟩
  change expectedFactorialMeasure (timeSliceConfigurationLaw P dt τ) J k = _
  rw [hLaw, expectedFactorialMeasure_gridOrderedLaw_eq_gridSymmetricLaw J μ F hF
    (fullGridKernelDensity_rowPerm K) k, hDensity]
  exact gridMarkedReference_withDensity_eq_spaceTimeReference D.interval
    D.isOpen_interval.measurableSet (fun z => ENNReal.ofReal (G z))
    (fun z hz => by rw [hzero z hz, ENNReal.ofReal_zero])

/-- Appendix B for conditioned paths from a deterministic strict start.
One jointly measurable scalar version, equal to the supplied density
almost everywhere at each interior start, works for every finite positive
schedule and every factorial correlation order. -/
theorem expectedFactorialMeasure_conditionedTimeSlices_of_admissible {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) :
    ∃ p : Time → ℝ → ℝ → ℝ,
      (∀ t, Measurable (Function.uncurry (p t))) ∧
      (∀ t u, 0 < t → u ∈ D.interval → D.p t u =ᵐ[volume.restrict D.interval] p t u) ∧
      ∀ (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (m k : ℕ),
        let P := cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
        let J := observationTimes dt (m+1)
        let τ := observationTimeEquiv dt hdt (m+1)
        let K := gridExtendedKernel ({ D with p := p } : DiffusionFamily) rate x (J:=J)
        (∀ᵐ z ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K z) ∧
          expectedFactorialMeasure (timeSliceConfigurationLaw P dt τ) J k =
            (spaceTimeReference J k).withDensity (fun z => ENNReal.ofReal (markedKernelDeterminant K z)) := by
  obtain ⟨p, hp, hae, _, hCK⟩ := exists_jointDensityVersion D hD
  refine ⟨p, hp, hae, fun dt hdt m k => ?_⟩
  exact expectedFactorialMeasure_conditionedTimeSlices_of_jointVersion
    ({ D with p := p } : DiffusionFamily) rate x (replaceBaseDensity_admissible D hD p hae)
    hAO hstrict hr hx hp hCK dt hdt k

end MatrixBMDrift.AppendixB
