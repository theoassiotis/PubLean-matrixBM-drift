module
public import MatrixBMDrift.Section5DegenerateStoppedComparison

/-! A maximal same-level collision lifetime cannot be finite after genuine
prefix comparison with the noncolliding global array. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- The precise finite obstruction in source equation(40). Cross-level wall
contacts are permitted and are not included in this collision event. -/
def DegenerateArraySameLevelCollision {n : ℕ} (x : HalfArray n) : Prop :=
  ∃ (k : Level n) (i j : Fin (rowWidth k)), i<j ∧ x k i=x k j

lemma InHalfArray.no_sameLevelCollision {n : ℕ} {x : HalfArray n} (hx : InHalfArray x) :
    ¬DegenerateArraySameLevelCollision x := by
  rintro ⟨k,i,j,hij,he⟩
  exact ((hx.1 k).2 hij).ne he

/-- Comparison strictly before a collision lifetime extends to its finite
endpoint by continuity. The actual endpoint collision is then impossible.
No agreement at the endpoint is assumed. -/
theorem degenerateStopped_lifetime_eq_top_of_comparison
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X Y : Time → Ω → HalfArray n} (lifetime : Ω → WithTop Time)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t, InHalfArray (X t ω))
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (h0 : X 0 =ᵐ[P] Y 0)
    (hAgree : ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time)<lifetime ω → X t ω=Y t ω)
    (hCollision : ∀ᵐ ω ∂P, ∀ r : Time, lifetime ω=(r : WithTop Time) →
      DegenerateArraySameLevelCollision (Y r ω)) :
    ∀ᵐ ω ∂P, lifetime ω=⊤ := by
  filter_upwards [hX,hY,h0,hAgree,hCollision] with ω hx hy h0 ha hc
  by_contra hn
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hn
  have he : X r ω=Y r ω := by
    by_cases hzero : r=0
    · simpa only [hzero] using h0
    · have hPos : 0<r := bot_lt_iff_ne_bot.mpr hzero
      have hSub : Iio r ⊆ {t : Time | X t ω=Y t ω} := by
        intro t ht
        exact ha t (hr ▸ (WithTop.coe_lt_coe.mpr ht))
      have hClosed : IsClosed {t : Time | X t ω=Y t ω} := isClosed_eq hx.1 hy
      have hMem : r∈closure (Iio r) := by
        rw [closure_Iio' (show (Iio r).Nonempty from ⟨0,hPos⟩)]
        exact le_rfl
      exact closure_minimal hSub hClosed hMem
  exact (hx.2 r).no_sameLevelCollision (he ▸ hc r hr.symm)

/-- Once the collision lifetime has been ruled out, pre-lifetime equality of
positions and the two individual pushes is an all-time indistinguishability
statement on the original sample space. -/
theorem degenerateStopped_allTime_agreement_of_lifetime_top
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X Y L U LP UP : Time → Ω → HalfArray n} {lifetime : Ω → WithTop Time}
    (hLife : ∀ᵐ ω ∂P, lifetime ω=⊤)
    (hAgree : ∀ᵐ ω ∂P, ∀ t : Time, (t : WithTop Time)<lifetime ω →
      X t ω=Y t ω ∧ L t ω=LP t ω ∧ U t ω=UP t ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω=Y t ω ∧ L t ω=LP t ω ∧ U t ω=UP t ω := by
  filter_upwards [hLife,hAgree] with ω hl ha t
  apply ha t
  rw [hl]
  exact WithTop.coe_lt_top t

end MatrixBMDrift
