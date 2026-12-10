module

public import InfiniteDyson.FiniteGapComparison
public import InfiniteDyson.SummedGapDisplacement
public import InfiniteDyson.InfiniteGapComparison

/-! Deterministic same-driver Bessel controls in Step 1 of Assiotis–Li,
Lemma 8.17, arXiv:2609.26386v1, (8.26)–(8.29). The Bessel equation,
reciprocal integrability, and positivity after the zero start are explicit
inputs; this module does not construct a Bessel process or its moments. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Cancellation of a common continuous driver gives the backward scalar
comparison underlying both (8.28) and (8.29). Positivity of `Q` after its
starting time is explicit, as supplied by a Bessel process of dimension at
least two. -/
theorem scalar_gap_bessel_comparison
    (L Q C G : ℝ → ℝ) {β s T : ℝ} (hβ : 0 ≤ β)
    (hLc : Continuous L) (hQc : Continuous Q) (hCc : Continuous C)
    (hL : ∀ v, 0 < L v)
    (hQ : ∀ v ∈ Icc s T, 0 ≤ Q v)
    (hQpos : ∀ v ∈ Ioc s T, 0 < Q v)
    (hC : ∀ v ∈ Icc s T, 0 ≤ C v)
    (hQi : ∀ v ∈ Icc s T, IntervalIntegrable (fun r => (Q r)⁻¹) volume s v)
    (hLe : ∀ v ∈ Icc s T,
      L v = L s + (G v - G s) + ∫ r in s..v, (β / L r - C r))
    (hQe : ∀ v ∈ Icc s T,
      Q v = G v - G s + β * ∫ r in s..v, (Q r)⁻¹) :
    ∀ u ∈ Icc s T, ∀ v ∈ Icc u T, L v - L u ≤ Q v := by
  let A : ℝ → ℝ := fun r => β / L r - C r
  let f : ℝ → ℝ := fun r => A r - β * (Q r)⁻¹
  have hAc : Continuous A := (continuous_const.div hLc (fun r => (hL r).ne')).sub hCc
  have hfm : Measurable f := hAc.measurable.sub
    (measurable_const.mul (measurable_inv.comp hQc.measurable))
  have hfi (v : ℝ) (hv : v ∈ Icc s T) : IntervalIntegrable f volume s v :=
    (hAc.intervalIntegrable _ _).sub ((hQi v hv).const_mul β)
  have hcancel (v : ℝ) (hv : v ∈ Icc s T) :
      L v - Q v = L s + ∫ r in s..v, f r := by
    have hi := intervalIntegral.integral_sub (hAc.intervalIntegrable (μ := volume) s v)
      ((hQi v hv).const_mul β)
    rw [intervalIntegral.integral_const_mul] at hi
    have hle := hLe v hv
    have hqe := hQe v hv
    change (∫ r in s..v, f r) = _ at hi
    rw [hi]
    linarith
  intro u hu v hv
  let D : ℝ → ℝ := fun r => L r - L u - Q r
  let E : ℝ → ℝ := fun r => max (D r) 0 ^ 2
  have hDc : Continuous D := (hLc.sub continuous_const).sub hQc
  have hEc : Continuous E := (hDc.max continuous_const).pow 2
  have hDd (x : ℝ) (hx : x ∈ Ioo u T) : HasDerivAt D (f x) x := by
    have hxS : x ∈ Ioo s T := ⟨hu.1.trans_lt hx.1, hx.2⟩
    have hxI : x ∈ Icc s T := ⟨hxS.1.le, hxS.2.le⟩
    have hfcont : ContinuousAt f x :=
      hAc.continuousAt.sub ((hQc.continuousAt.inv₀ (hQpos x ⟨hxS.1, hxS.2.le⟩).ne').const_mul β)
    have hi := intervalIntegral.integral_hasDerivAt_right (hfi x hxI)
      hfm.aestronglyMeasurable.stronglyMeasurableAtFilter hfcont
    apply (hi.const_add (L s - L u)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hxS] with y hy
    have he := hcancel y ⟨hy.1.le, hy.2.le⟩
    change L y - L u - Q y = (L s - L u) + ∫ r in s..y, f r
    linarith
  have hEd (x : ℝ) (hx : x ∈ Ioo u T) :
      HasDerivAt E (2 * max (D x) 0 * f x) x :=
    (hasDerivAt_max_zero_sq (D x)).comp x (hDd x hx)
  have hanti : AntitoneOn E (Icc u T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u T) hEc.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hEd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hEd x hx).deriv]
      by_cases hd : 0 < D x
      · have hxI : x ∈ Icc s T := ⟨hu.1.trans hx.1.le, hx.2.le⟩
        have hqx : 0 < Q x := hQpos x ⟨hu.1.trans_lt hx.1, hx.2.le⟩
        have hQL : Q x ≤ L x := by
          dsimp [D] at hd
          linarith [hL u]
        have hinv := mul_le_mul_of_nonneg_left (inv_anti₀ hqx hQL) hβ
        have hfn : f x ≤ 0 := by
          dsimp [f, A]
          rw [div_eq_mul_inv]
          linarith [hC x hxI]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfn
      · rw [max_eq_right (le_of_not_gt hd), mul_zero, zero_mul]
  have hEu : E u = 0 := by
    dsimp [E, D]
    rw [sub_self, zero_sub, max_eq_right (neg_nonpos.mpr (hQ u hu))]
    norm_num
  have hEv : E v ≤ 0 := by
    simpa only [hEu] using hanti ⟨le_rfl, hu.2⟩ hv hv.1
  have hpos : 0 ≤ max (D v) 0 := le_max_right _ _
  have hsq : max (D v) 0 ^ 2 ≤ 0 := hEv
  have hle : D v ≤ 0 := by nlinarith [le_max_left (D v) 0]
  dsimp [D] at hle
  linarith


/-- Nonnegative-time version, with the source clamping convention in the
Lebesgue integrals. This is a deterministic conditional statement about a
supplied Bessel path, not an existence assertion. -/
theorem time_gap_bessel_comparison
    (L Q C G : Time → ℝ) {β : ℝ} {s T : Time} (hβ : 0 ≤ β)
    (hLc : Continuous L) (hQc : Continuous Q) (hCc : Continuous C)
    (hL : ∀ v, 0 < L v)
    (hQ : ∀ v ∈ Icc s T, 0 ≤ Q v)
    (hQpos : ∀ v ∈ Ioc s T, 0 < Q v)
    (hC : ∀ v ∈ Icc s T, 0 ≤ C v)
    (hQi : ∀ v ∈ Icc s T,
      IntervalIntegrable (fun r : ℝ => (Q r.toNNReal)⁻¹) volume (s : ℝ) (v : ℝ))
    (hLe : ∀ v ∈ Icc s T,
      L v = L s + (G v - G s) + ∫ r in (s : ℝ)..(v : ℝ), (β / L r.toNNReal - C r.toNNReal))
    (hQe : ∀ v ∈ Icc s T,
      Q v = G v - G s + β * ∫ r in (s : ℝ)..(v : ℝ), (Q r.toNNReal)⁻¹) :
    ∀ u ∈ Icc s T, ∀ v ∈ Icc u T, L v - L u ≤ Q v := by
  have hmap (r : ℝ) (hr : r ∈ Icc (s : ℝ) (T : ℝ)) : r.toNNReal ∈ Icc s T := by
    constructor
    · simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hr.1
    · simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hr.2
  have hclamp (r : ℝ) (hr : r ∈ Icc (s : ℝ) (T : ℝ)) :
      (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (s.coe_nonneg.trans hr.1)
  have hreal := scalar_gap_bessel_comparison
    (fun r : ℝ => L r.toNNReal) (fun r : ℝ => Q r.toNNReal)
    (fun r : ℝ => C r.toNNReal) (fun r : ℝ => G r.toNNReal) hβ
    (hLc.comp continuous_real_toNNReal) (hQc.comp continuous_real_toNNReal)
    (hCc.comp continuous_real_toNNReal) (fun r => hL r.toNNReal)
    (fun r hr => hQ _ (hmap r hr))
    (fun r hr => hQpos r.toNNReal ⟨by
      apply NNReal.coe_lt_coe.mp
      rw [hclamp r ⟨hr.1.le, hr.2⟩]
      exact hr.1, (hmap r ⟨hr.1.le, hr.2⟩).2⟩)
    (fun r hr => hC _ (hmap r hr))
    (fun r hr => by simpa only [hclamp r hr] using hQi _ (hmap r hr))
    (fun r hr => by simpa only [Real.toNNReal_coe, hclamp r hr] using hLe _ (hmap r hr))
    (fun r hr => by simpa only [Real.toNNReal_coe, hclamp r hr] using hQe _ (hmap r hr))
  intro u hu v hv
  have hu' : (u : ℝ) ∈ Icc (s : ℝ) (T : ℝ) := by exact_mod_cast hu
  have hv' : (v : ℝ) ∈ Icc (u : ℝ) (T : ℝ) := by exact_mod_cast hv
  simpa only [Real.toNNReal_coe] using hreal (u : ℝ) hu' (v : ℝ) hv'

/-- Actual compact-time supremum of the supplied Bessel control. -/
def besselPrefixSup (Q : Time → ℝ) (s T : Time) : ℝ := sSup (Q '' Icc s T)

/-- Actual compact-time infimum of a gap path. -/
def gapPrefixInf (L : Time → ℝ) (s T : Time) : ℝ := sInf (L '' Icc s T)

/-- The forward and backward sup/inf consequences (8.27)–(8.29), abstracted
from the checked same-driver comparison. -/
theorem bessel_comparison_prefix_bounds
    {L Q : Time → ℝ} {s T : Time} (hsT : s ≤ T)
    (hQc : Continuous Q) (hL : ∀ u, 0 ≤ L u)
    (hcomp : ∀ u ∈ Icc s T, ∀ v ∈ Icc u T, L v - L u ≤ Q v) :
    (∀ v ∈ Icc s T, -L s ≤ L v - L s ∧ L v - L s ≤ besselPrefixSup Q s T) ∧
    L T - gapPrefixInf L s T ≤ Q T ∧ Q T ≤ besselPrefixSup Q s T := by
  have hQb : BddAbove (Q '' Icc s T) := (isCompact_Icc.image hQc).bddAbove
  have hQle (v : Time) (hv : v ∈ Icc s T) : Q v ≤ besselPrefixSup Q s T :=
    le_csSup hQb (mem_image_of_mem Q hv)
  have hnonempty : (L '' Icc s T).Nonempty := ⟨L s, mem_image_of_mem L ⟨le_rfl, hsT⟩⟩
  have hInf : L T - Q T ≤ gapPrefixInf L s T := by
    apply le_csInf hnonempty
    rintro y ⟨u, hu, rfl⟩
    have he := hcomp u hu T ⟨hu.2, le_rfl⟩
    linarith
  refine ⟨?_, by linarith, hQle T ⟨hsT, le_rfl⟩⟩
  intro v hv
  exact ⟨by linarith [hL v], (hcomp s ⟨le_rfl, hsT⟩ v hv).trans (hQle v hv)⟩


/-- The upper interaction of one adjacent gap is exactly its reciprocal. -/
theorem summedGapUpper_adjacent_eq_inv (x : ℤ → ℝ) (i : ℤ) :
    summedGapUpper x i (i + 1) = (realGaps x i)⁻¹ := by
  have hIoc : Finset.Ioc i (i + 1) = {i + 1} := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  have hIco : Finset.Ico i (i + 1) = {i} := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  simp only [summedGapUpper, hIoc, hIco, Finset.sum_singleton, realGaps]
  ring

/-- Actual finite gap processes satisfy the Bessel controls conditional on a
supplied zero-start Bessel equation driven by their own adjacent Brownian
increment. The common probability-one event covers all finite active labels,
all start/horizon times and every supplied control path. -/
theorem FiniteDysonSolution.ae_bessel_gap_controls
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, i ∈ J → i + 1 ∈ J → ∀ s T : Time, s ≤ T →
      ∀ Q : Time → ℝ, Continuous Q →
      (∀ v ∈ Icc s T, 0 ≤ Q v) → (∀ v ∈ Ioc s T, 0 < Q v) →
      (∀ v ∈ Icc s T,
        IntervalIntegrable (fun r : ℝ => (Q r.toNNReal)⁻¹) volume (s : ℝ) (v : ℝ)) →
      (∀ v ∈ Icc s T, Q v =
        (B (i + 1) v ω - B i v ω) - (B (i + 1) s ω - B i s ω) +
        β * ∫ r in (s : ℝ)..(v : ℝ), (Q r.toNNReal)⁻¹) →
      (∀ u ∈ Icc s T, ∀ v ∈ Icc u T,
        realGaps (fun j => X j v ω) i - realGaps (fun j => X j u ω) i ≤ Q v) ∧
      (∀ v ∈ Icc s T,
        -realGaps (fun j => X j s ω) i ≤
          realGaps (fun j => X j v ω) i - realGaps (fun j => X j s ω) i ∧
        realGaps (fun j => X j v ω) i - realGaps (fun j => X j s ω) i ≤ besselPrefixSup Q s T) ∧
      realGaps (fun j => X j T ω) i -
        gapPrefixInf (fun v => realGaps (fun j => X j v ω) i) s T ≤ Q T ∧
      Q T ≤ besselPrefixSup Q s T := by
  filter_upwards [hX.2, hX.ae_summed_gap_equation] with ω hω heq
  intro i hi hi1 s T hsT Q hQc hQ hQpos hQi hQe
  have hsub : Finset.Icc i (i + 1) ⊆ J := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have : j = i ∨ j = i + 1 := by omega
    rcases this with rfl | rfl <;> assumption
  let L : Time → ℝ := fun t => realGaps (fun j => X j t ω) i
  let C : Time → ℝ := fun t => β * summedGapLower J (fun j => X j t ω) i (i + 1)
  let G : Time → ℝ := fun t => B (i + 1) t ω - B i t ω
  have hLc : Continuous L := (hω.1 (i + 1) hi1).sub (hω.1 i hi)
  have hLp (t : Time) : 0 < L t := sub_pos.mpr (hω.2.1 t i (i + 1) hi hi1 (by omega))
  have ho (t : Time) : StrictMonoOn (fun j => X j t ω) (↑J : Set ℤ) :=
    fun j hj k hk hjk => hω.2.1 t j k hj hk hjk
  have hCc : Continuous C :=
    (continuous_summedGapLower (by omega : i < i + 1) hsub hω.1 ho).const_mul β
  have hCn (t : Time) : 0 ≤ C t := mul_nonneg hβ
    (summedGapUpper_lower_nonneg (by omega : i < i + 1) hsub (ho t)).2
  have hLe (v : Time) (hv : v ∈ Icc s T) :
      L v = L s + (G v - G s) +
        ∫ r in (s : ℝ)..(v : ℝ), (β / L r.toNNReal - C r.toNNReal) := by
    have he := (heq i (i + 1) (by omega) hsub s v).2.2
    have hInt : (∫ r in (s : ℝ)..(v : ℝ), (β / L r.toNNReal - C r.toNNReal)) =
        β * ∫ r in (s : ℝ)..(v : ℝ),
          (summedGapUpper (fun j => X j r.toNNReal ω) i (i + 1) -
            summedGapLower J (fun j => X j r.toNNReal ω) i (i + 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      rw [summedGapUpper_adjacent_eq_inv]
      dsimp [L, C]
      rw [div_eq_mul_inv]
      ring
    rw [hInt]
    dsimp [L, G]
    unfold realGaps at he ⊢
    linarith
  have hcomp := time_gap_bessel_comparison L Q C G hβ hLc hQc hCc hLp hQ hQpos
    (fun t _ => hCn t) hQi hLe hQe
  have hb := bessel_comparison_prefix_bounds hsT hQc (fun t => (hLp t).le) hcomp
  exact ⟨hcomp, hb⟩


/-- The initial-data normalization in (8.27): Brownian zero starts identify
the time-zero gap with the prescribed initial gap. Bessel construction and
its positive-after-start property remain explicit inputs. -/
theorem FiniteDysonSolution.ae_initial_bessel_gap_bounds
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) (hB : BrownianFamily P F B) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, i ∈ J → i + 1 ∈ J → ∀ T : Time,
      ∀ Q : Time → ℝ, Continuous Q →
      (∀ v ∈ Icc 0 T, 0 ≤ Q v) → (∀ v ∈ Ioc 0 T, 0 < Q v) →
      (∀ v ∈ Icc 0 T,
        IntervalIntegrable (fun r : ℝ => (Q r.toNNReal)⁻¹) volume 0 (v : ℝ)) →
      (∀ v ∈ Icc 0 T, Q v = B (i + 1) v ω - B i v ω +
        β * ∫ r in (0 : ℝ)..(v : ℝ), (Q r.toNNReal)⁻¹) →
      ∀ v ∈ Icc 0 T,
        -realGaps x i ≤ realGaps (fun j => X j v ω) i - realGaps x i ∧
        realGaps (fun j => X j v ω) i - realGaps x i ≤ besselPrefixSup Q 0 T := by
  have hb := ae_all_iff.mpr fun i => (hB.1 i).1.eval_zero_ae_eq_zero
  filter_upwards [hX.2, hX.ae_bessel_gap_controls hβ, hb] with ω hω he hbω
  intro i hi hi1 T Q hQc hQ hQpos hQi hQe v hv
  have hzero (j : ℤ) (hj : j ∈ J) : X j 0 ω = x j := by
    have he0 := (hω.2.2 j hj 0).2
    simpa only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero, hbω j] using he0
  have hQe' (u : Time) (hu : u ∈ Icc 0 T) : Q u =
      (B (i + 1) u ω - B i u ω) - (B (i + 1) 0 ω - B i 0 ω) +
      β * ∫ r in ((0 : Time) : ℝ)..(u : ℝ), (Q r.toNNReal)⁻¹ := by
    simpa only [hbω, sub_zero, NNReal.coe_zero] using hQe u hu
  have hbound := (he i hi hi1 0 T bot_le Q hQc hQ hQpos
    (by simpa only [NNReal.coe_zero] using hQi) hQe').2.1 v hv
  simpa only [realGaps, hzero (i + 1) hi1, hzero i hi] using hbound


/-- Supplied regular shifted Dyson solutions have the same Bessel backward
control. Their common deterministic particle drift shift cancels in the gap
equation, and the actual infinite exterior compression is nonnegative. -/
theorem RegularDysonSolution.ae_bessel_gap_comparison
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β κ ρ p γ : ℝ} {x : ℤ → ℝ}
    (hX : RegularDysonSolution P F B β κ ρ p γ x X)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ s T : Time, s ≤ T →
      ∀ Q : Time → ℝ, Continuous Q →
      (∀ v ∈ Icc s T, 0 ≤ Q v) → (∀ v ∈ Ioc s T, 0 < Q v) →
      (∀ v ∈ Icc s T,
        IntervalIntegrable (fun r : ℝ => (Q r.toNNReal)⁻¹) volume (s : ℝ) (v : ℝ)) →
      (∀ v ∈ Icc s T, Q v =
        (B (i + 1) v ω - B i v ω) - (B (i + 1) s ω - B i s ω) +
        β * ∫ r in (s : ℝ)..(v : ℝ), (Q r.toNNReal)⁻¹) →
      (∀ u ∈ Icc s T, ∀ v ∈ Icc u T,
        realGaps (fun j => X j v ω) i - realGaps (fun j => X j u ω) i ≤ Q v) ∧
      realGaps (fun j => X j T ω) i -
        gapPrefixInf (fun v => realGaps (fun j => X j v ω) i) s T ≤ Q T ∧
      Q T ≤ besselPrefixSup Q s T := by
  filter_upwards [hX.2, hX.ae_adjacent_gap_equation] with ω hω heq
  intro i s T hsT Q hQc hQ hQpos hQi hQe
  let q : Time → ℤ → ℝ := fun t j => X j t ω
  let L : Time → ℝ := fun t => realGaps (q t) i
  let E : Time → ℝ := fun t => infiniteExteriorGapCompression (Finset.Icc i (i + 1)) (q t) i
  let C : Time → ℝ := fun t => β / 2 * E t
  let G : Time → ℝ := fun t => B (i + 1) t ω - B i t ω
  let D : Time → ℝ := fun t => infiniteGapDrift (q t) i
  have hreg : RegularGapPath κ ρ p q := hω.2.1
  have hi : i ∈ Finset.Icc i (i + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hi1 : i + 1 ∈ Finset.Icc i (i + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hLc : Continuous L := hreg.2.1 i
  have hLp (t : Time) : 0 < L t := hreg.1 t i
  have hEc : Continuous E := hreg.continuous_infiniteExteriorGapCompression hκ hρ hi hi1
  have hCc : Continuous C := hEc.const_mul (β / 2)
  have hCn (t : Time) : 0 ≤ C t :=
    mul_nonneg (by positivity) (infiniteExteriorGapCompression_nonneg (hLp t).le)
  have hforce (t : Time) : D t = 2 / L t - E t := by
    obtain ⟨A, M, hc⟩ := hreg.2.2 t
    have hr : RegularGaps κ ρ p (realGaps (q t)) := ⟨hreg.1 t, A, M, hc t le_rfl⟩
    change infiniteGapDrift (q t) i = _
    rw [hr.infiniteGapDrift_eq_internal_sub_exterior hκ hρ hi hi1, finiteGapDrift,
      finiteDrift_internal_difference_eq_summedGapUpper _ (by omega), summedGapUpper_adjacent_eq_inv]
    dsimp [L, E]
    rw [div_eq_mul_inv]
  have hDc : Continuous D := by
    apply ((continuous_const.div hLc (fun t => (hLp t).ne')).sub hEc).congr
    intro t
    exact (hforce t).symm
  have hLe (v : Time) (hv : v ∈ Icc s T) :
      L v = L s + (G v - G s) +
        ∫ r in (s : ℝ)..(v : ℝ), (β / L r.toNNReal - C r.toNNReal) := by
    have hDreal := hDc.comp continuous_real_toNNReal
    have hInt : (∫ r in (s : ℝ)..(v : ℝ), (β / L r.toNNReal - C r.toNNReal)) =
        β / 2 * ((∫ r in (0 : ℝ)..(v : ℝ), D r.toNNReal) -
          (∫ r in (0 : ℝ)..(s : ℝ), D r.toNNReal)) := by
      have hiadd := intervalIntegral.integral_add_adjacent_intervals
        (hDreal.intervalIntegrable (μ := volume) 0 (s : ℝ))
        (hDreal.intervalIntegrable (μ := volume) (s : ℝ) (v : ℝ))
      dsimp only [Function.comp_apply] at hiadd
      have hdiff : (∫ r in (s : ℝ)..(v : ℝ), D r.toNNReal) =
          (∫ r in (0 : ℝ)..(v : ℝ), D r.toNNReal) -
          (∫ r in (0 : ℝ)..(s : ℝ), D r.toNNReal) := by linarith
      rw [← hdiff, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      rw [hforce]
      dsimp [C]
      ring
    rw [hInt]
    have hvEq := (heq i v).2
    have hsEq := (heq i s).2
    change L v = realGaps x i + G v + β / 2 * ∫ r in (0 : ℝ)..(v : ℝ), D r.toNNReal at hvEq
    change L s = realGaps x i + G s + β / 2 * ∫ r in (0 : ℝ)..(s : ℝ), D r.toNNReal at hsEq
    linarith
  have hcomp := time_gap_bessel_comparison L Q C G hβ hLc hQc hCc hLp hQ hQpos
    (fun t _ => hCn t) hQi hLe hQe
  have hb := bessel_comparison_prefix_bounds hsT hQc (fun t => (hLp t).le) hcomp
  exact ⟨hcomp, hb.2⟩

end
end InfiniteDyson
