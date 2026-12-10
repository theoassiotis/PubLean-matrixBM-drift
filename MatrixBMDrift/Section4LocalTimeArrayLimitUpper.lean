module
public import MatrixBMDrift.Section4LocalTimeArrayLimit

/-! # Upper-wall orientation of the actual own-push curvature limit -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation
namespace MatrixBMDrift

/-- The nonnegative upper adjacent gap has actual half-curvature limit equal
to the supplied own upper regulator, under the two neighboring-push null inputs. -/
theorem IsReflectedHalfArray.upper_gap_half_curvature_tendsto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b)
    (ha : ContinuousOn a (Ioi 0)) (hb : ∀ k, ContinuousOn (b k) (Ioi 0))
    (ha0 : ∀ z > 0, 0 ≤ a z) (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, X t ω i.1 i.2 ≠ X t ω j.1 j.2)
    (T : Time)
    (hNoNeighbor : ∀ᵐ ω ∂P,
      ((localTimeArrayRegulator L j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2 = X t ω j.1 j.2} = 0 ∧
      ((localTimeArrayRegulator U j ω).measure.restrict (Icc 0 T))
        {t | X t ω i.1 i.2 = X t ω j.1 j.2} = 0) :
    TendstoInMeasure P (fun (m : ℕ) ω => (1/2:ℝ)*curvatureIntegral
      (fun t ω => X t ω j.1 j.2-X t ω i.1 i.2)
      (fun t ω => 2*a (X t ω j.1 j.2)+2*a (X t ω i.1 i.2))
      (fun _ => T) (1/(m+1:ℝ)) ω) atTop (fun ω => U T ω i.1 i.2) := by
  classical
  letI : IsProbabilityMeasure P.completion := completion_probability P
  obtain ⟨S,hSX,hSeq⟩ := hRef.exists_localTimeData ha hb
  have hGeom := hRef.2.2.2.2.2.2.2.1
  have hReg : ∀ᵐ ω ∂P.completion, ∀ k,
      S.kL k ω = localTimeArrayRegulator L k ω ∧ S.kU k ω = localTimeArrayRegulator U k ω := by
    filter_upwards [hGeom,hSeq] with ω hg he k
    constructor
    · apply StieltjesFunction.ext
      intro t
      exact (he t k).2.2.1 |>.trans
        (localTimeArrayRegulator_apply L k ω (hg.2.2 k).1.2.1 (hg.2.2 k).1.2.2.1 t).symm
    · apply StieltjesFunction.ext
      intro t
      exact (he t k).2.2.2 |>.trans
        (localTimeArrayRegulator_apply U k ω (hg.2.2 k).2.2.1 (hg.2.2 k).2.2.2.1 t).symm
  have hNonneg : ∀ᵐ ω ∂P.completion, ∀ t ≤ T,
      0 ≤ trace (differenceCoefficients j i) 0 (S.X t ω) := by
    filter_upwards [hGeom] with ω hg t _
    rw [difference_trace,hSX,hSX,sub_nonneg]
    have h := (hg.1 t).2 i |>.2 (j.1.val,j.2.val) (by simp [hNeighbor])
    simpa only [arrayAt_particle] using h
  have hXm : ∀ t, StronglyMeasurable (fun ω => X t ω j.1 j.2-X t ω i.1 i.2) := by
    intro t
    have hm := hRef.2.2.2.2.2.2.1 t |>.1
    have hle := naturalPast_le W hRef.2.1 t
    have hz := hRef.2.2.1.comap_le
    exact ((((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp hm)).sub
      ((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp hm))).mono
        (sup_le hle hz) le_rfl).stronglyMeasurable
  have hOcc := ae_zero_occupation_of_fixedTime_avoidance
    (fun t ω => X t ω j.1 j.2-X t ω i.1 i.2) hXm
    (hGeom.mono (fun ω hg =>
      ((continuous_apply j.2).comp ((continuous_apply j.1).comp hg.2.1)).sub
        ((continuous_apply i.2).comp ((continuous_apply i.1).comp hg.2.1))))
    (fun t ht => (hAvoid t ht).mono (fun _ h => sub_ne_zero.mpr h.symm))
  have hOccupation : ∀ᵐ ω ∂P.completion, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      trace (differenceCoefficients j i) 0 (S.X r.toNNReal ω) ≠ 0 := by
    filter_upwards [hOcc] with ω ho
    simpa only [difference_trace,hSX] using ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ho
  have hContact : ∀ᵐ ω ∂P.completion,
      (∀ᵐ t ∂(S.kU i ω).measure.restrict (Icc 0 T), trace (differenceCoefficients j i) 0 (S.X t ω)=0) ∧
      (∀ k, differenceCoefficients j i k ≠ 0 → ¬ (false=true ∧ k=i) →
        ∀ᵐ t ∂(S.kL k ω).measure.restrict (Icc 0 T), trace (differenceCoefficients j i) 0 (S.X t ω)≠0) ∧
      (∀ k, differenceCoefficients j i k ≠ 0 → ¬ (false=false ∧ k=i) →
        ∀ᵐ t ∂(S.kU k ω).measure.restrict (Icc 0 T), trace (differenceCoefficients j i) 0 (S.X t ω)≠0) := by
    filter_upwards [hGeom,hSeq,hReg,hNoNeighbor] with ω hg he hr hn
    have hL (k : Particle n) := (hg.2.2 k).1.stieltjes_ae_wall
      ((continuous_apply k.2).comp ((continuous_apply k.1).comp hg.2.1))
      (fun wall hw => by
        obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
        exact (continuous_arrayAt v.1 v.2).comp hg.2.1)
      (S.kL k ω) (fun t => (he t k).2.2.1)
    have hU (k : Particle n) := (hg.2.2 k).2.stieltjes_ae_wall
      ((continuous_apply k.2).comp ((continuous_apply k.1).comp hg.2.1))
      (fun wall hw => by
        obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
        exact (continuous_arrayAt v.1 v.2).comp hg.2.1)
      (S.kU k ω) (fun t => (he t k).2.2.2)
    have hjL : ∀ᵐ t ∂(S.kL j ω).measure.restrict (Icc 0 T), X t ω i.1 i.2 ≠ X t ω j.1 j.2 := by
      rw [(hr j).1]
      exact ae_iff.mpr (by simpa only [not_not] using hn.1)
    have hjU : ∀ᵐ t ∂(S.kU j ω).measure.restrict (Icc 0 T), X t ω i.1 i.2 ≠ X t ω j.1 j.2 := by
      rw [(hr j).2]
      exact ae_iff.mpr (by simpa only [not_not] using hn.2)
    refine ⟨?_,?_,?_⟩
    · filter_upwards [ae_restrict_of_ae (hU i)] with t ht
      obtain ⟨wall,hw,heq⟩ := ht
      simp only [hNeighbor,Option.map_some,Option.mem_some_iff] at hw
      subst wall
      simpa only [difference_trace,hSX,arrayAt_particle,sub_eq_zero] using heq.symm
    · intro k hck _
      by_cases hki : k=i
      · subst k
        filter_upwards [ae_restrict_of_ae (hL i)] with t ht
        obtain ⟨wall,hw,heq⟩ := ht
        obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hw
        rw [difference_trace,hSX,hSX,sub_ne_zero]
        intro heqj
        have hlt := halfArray_lowerNeighbor_lt_upperNeighbor (hg.1 t) i hv
          (show (j.1.val,j.2.val) ∈ upperNeighbor i by simp [hNeighbor])
        dsimp only at heq
        rw [arrayAt_particle,← heq,heqj] at hlt
        exact (lt_irrefl _) hlt
      · have hk : k=j := by
          by_contra hkj
          exact hck (by simp [differenceCoefficients,hki,hkj])
        subst k
        simpa only [difference_trace,hSX,sub_ne_zero,ne_comm] using hjL
    · intro k hck hki
      have hk : k=j := by
        by_contra hkj
        have hki' : k ≠ i := fun h => hki ⟨rfl,h⟩
        exact hck (by simp [differenceCoefficients,hki',hkj])
      subst k
      simpa only [difference_trace,hSX,sub_ne_zero,ne_comm] using hjU
  have hlimit := S.curvature_tendsto_selectedPush (differenceCoefficients j i) 0 T (fun _ => T)
    (isStoppingTime_const S.filtration T) (ae_of_all _ (fun _ => le_rfl))
    hNonneg hOccupation i false hContact
  have hcoef : differenceCoefficients j i i = -1 := by simp [differenceCoefficients,hij.symm]
  simp only [Bool.false_eq_true,ite_false,hcoef,neg_neg,one_mul] at hlimit
  apply hlimit.congr
  · intro m
    filter_upwards [hSeq,hGeom] with ω he hg
    congr 1
    unfold curvatureIntegral
    congr 1
    funext r
    dsimp only
    rw [difference_trace,hSX,hSX,difference_quadratic j i hij.symm,(he _ j).1,(he _ i).1,
      Real.sq_sqrt (mul_nonneg (by norm_num) (ha0 _ ((hg.1 _).1 j.1 |>.1 j.2))),
      Real.sq_sqrt (mul_nonneg (by norm_num) (ha0 _ ((hg.1 _).1 i.1 |>.1 i.2)))]
  · exact hSeq.mono (fun _ he => (he T i).2.2.2)

end MatrixBMDrift
