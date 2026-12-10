module

public import InfiniteDyson.BesselPrefixMoments
public import InfiniteDyson.BesselGapParity
public import InfiniteDyson.TsaiBlockSummability
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Chernoff and Borel–Cantelli estimates for the parity-dependent Bessel
blocks in Assiotis–Li, Lemma 8.17, Step 2. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson
noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Summable bounds on all countably many block exceptions give one
almost-sure threshold beyond which every spatial block is good. -/
theorem ae_eventually_all_blocks_of_summable_bound
    {ι : Type*} [Countable ι] (E : ℕ → ι → Set Ω) (w : ℕ → ι → ℝ)
    (hw : ∀ k b, 0 ≤ w k b) (hs : Summable (fun p : ℕ × ι => w p.1 p.2))
    (hprob : ∀ k b, P.real (E k b) ≤ w k b) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b, ω ∉ E k b := by
  have hsum : (∑' p : ℕ × ι, P (E p.1 p.2)) ≠ ⊤ := by
    have hbound : (∑' p : ℕ × ι, P (E p.1 p.2)) ≤
        ∑' p : ℕ × ι, ENNReal.ofReal (w p.1 p.2) := by
      apply ENNReal.tsum_le_tsum
      intro p
      rw [show P (E p.1 p.2) = ENNReal.ofReal (P.real (E p.1 p.2)) from
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm]
      exact ENNReal.ofReal_le_ofReal (hprob p.1 p.2)
    have hh : (∑' p : ℕ × ι, ENNReal.ofReal (w p.1 p.2)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun p : ℕ × ι => w p.1 p.2)
        (fun p => hw p.1 p.2) hs]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hh hbound
  filter_upwards [ae_finite_setOfPred_mem hsum] with ω hfinite
  have hf := hfinite.image (fun p : ℕ × ι => p.1)
  obtain ⟨K, hK⟩ := hf.bddAbove
  refine ⟨K + 1, ?_⟩
  intro k hk b hb
  have hle := hK (mem_image_of_mem (fun p : ℕ × ι => p.1)
    (show (k, b) ∈ {p : ℕ × ι | ω ∈ E p.1 p.2} from hb))
  omega

/-- The parity class of an integer gap label. -/
abbrev GapParityClass (p : Fin 2) := {i : ℤ // i % 2 = (p.val : ℤ)}

omit [IsProbabilityMeasure P] in
theorem iIndepFun_gapParity_of_two_mul_add {X : ℤ → Ω → ℝ}
    (h : ∀ p : Fin 2, iIndepFun (fun n : ℤ => X (2 * n + (p.val : ℤ))) P)
    (p : Fin 2) : iIndepFun (fun i : GapParityClass p => X i.val) P := by
  have he (i : GapParityClass p) : 2 * (i.val / 2) + (p.val : ℤ) = i.val := by
    have hi := i.property
    omega
  have hinj : Function.Injective (fun i : GapParityClass p => i.val / 2) := by
    intro i j hij
    change i.val / 2 = j.val / 2 at hij
    apply Subtype.ext
    rw [← he i, ← he j, hij]
  have hh := (h p).precomp hinj
  simpa only [he] using hh

def blockParityPart (A : Finset ℤ) (p : Fin 2) : Finset ℤ :=
  A.filter (fun i => i % 2 = (p.val : ℤ))

theorem sum_blockParityParts (A : Finset ℤ) (f : ℤ → ℝ) :
    (∑ i ∈ blockParityPart A 0, f i) + (∑ i ∈ blockParityPart A 1, f i) = ∑ i ∈ A, f i := by
  simp only [blockParityPart, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hp with h | h <;> simp [h]

theorem card_blockParityParts (A : Finset ℤ) :
    ((blockParityPart A 0).card : ℝ) + (blockParityPart A 1).card = (A.card : ℝ) := by
  simpa using sum_blockParityParts A (fun _ => (1 : ℝ))

theorem sum_subtype_gapParity (A : Finset ℤ) (p : Fin 2) (f : ℤ → ℝ) :
    (∑ i ∈ A.subtype (fun j => j % 2 = (p.val : ℤ)), f i.val) =
      ∑ i ∈ blockParityPart A p, f i := by
  simp only [Finset.subtype, Finset.sum_map]
  change (∑ i ∈ (A.filter (fun j => j % 2 = (p.val : ℤ))).attach, f i.val) = _
  exact Finset.sum_attach _ f

omit [IsProbabilityMeasure P] in
theorem iIndepFun_integrable_exp_mul_sum_ae {ι : Type*} {X : ι → Ω → ℝ}
    [IsFiniteMeasure P] (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) (t : ℝ)
    (hInt : ∀ i ∈ S, Integrable (fun ω => Real.exp (t * X i ω)) P) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ S, X i ω))) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hrec := ih (fun j hj => hInt j (Finset.mem_insert_of_mem hj))
    have hInd := (hind.indepFun_finsetSum_of_notMem₀ hX hi).symm
    have hrec' : Integrable (fun ω => Real.exp (t * (∑ j ∈ S, X j) ω)) P := by
      simpa only [Finset.sum_apply] using hrec
    have hh := hInd.integrable_exp_mul_add (hInt i (Finset.mem_insert_self _ _)) hrec'
    simpa only [Finset.sum_insert hi, Pi.add_apply, Finset.sum_apply] using hh

/-- A uniform scalar MGF bound propagates to a finite independent sum.
The normalized exponential has expectation at most one. -/
theorem normalized_exponential_independent_sum_le_one
    {ι : Type*} {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (S : Finset ι) (t q : ℝ)
    (hInt : ∀ i, Integrable (fun ω => Real.exp (t * X i ω)) P)
    (hmgf : ∀ i, mgf (X i) P t ≤ Real.exp (t * q)) :
    Integrable (fun ω => Real.exp (t * ((∑ i ∈ S, X i ω) - q * S.card))) P ∧
      (∫ ω, Real.exp (t * ((∑ i ∈ S, X i ω) - q * S.card)) ∂P) ≤ 1 := by
  have hi := iIndepFun_integrable_exp_mul_sum_ae hind hX S t (fun i _ => hInt i)
  have he (ω) : Real.exp (t * ((∑ i ∈ S, X i ω) - q * S.card)) =
      Real.exp (t * (∑ i ∈ S, X i ω)) * Real.exp (-t * q * S.card) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : mgf (fun ω => ∑ i ∈ S, X i ω) P t ≤ Real.exp (t * q * S.card) := by
    have hh := hind.mgf_sum₀ hX S (t := t)
    have hfun : (∑ i ∈ S, X i) = (fun ω => ∑ i ∈ S, X i ω) := by
      funext ω
      simp only [Finset.sum_apply]
    rw [hfun] at hh
    rw [hh]
    calc
      (∏ i ∈ S, mgf (X i) P t) ≤ ∏ _i ∈ S, Real.exp (t * q) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
          (fun i _ => hmgf i)
      _ = _ := by simp only [Finset.prod_const]; rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨by simp_rw [he]; exact hi.mul_const _, ?_⟩
  simp_rw [he]
  rw [integral_mul_const]
  have hh := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-t * q * S.card)).le
  refine hh.trans_eq ?_
  rw [← Real.exp_add]
  have heq : t * q * (S.card : ℝ) + -t * q * (S.card : ℝ) = 0 := by ring
  rw [heq, Real.exp_zero]


/-- Cauchy across the two parity classes costs a factor two in the MGF
parameter, but requires no independence between the classes and no balance
condition on the finite set. -/
theorem normalized_exponential_parity_sum_le_one
    {X : ℤ → Ω → ℝ}
    (hind : ∀ p : Fin 2, iIndepFun (fun n : ℤ => X (2 * n + (p.val : ℤ))) P)
    (hX : ∀ i, AEMeasurable (X i) P) (A : Finset ℤ) (t q : ℝ)
    (hInt : ∀ i, Integrable (fun ω => Real.exp ((2 * t) * X i ω)) P)
    (hmgf : ∀ i, mgf (X i) P (2 * t) ≤ Real.exp ((2 * t) * q)) :
    Integrable (fun ω => Real.exp (t * ((∑ i ∈ A, X i ω) - q * A.card))) P ∧
      (∫ ω, Real.exp (t * ((∑ i ∈ A, X i ω) - q * A.card)) ∂P) ≤ 1 := by
  classical
  let Z (p : Fin 2) (ω : Ω) := (∑ i ∈ blockParityPart A p, X i ω) -
    q * (blockParityPart A p).card
  have hZm (p : Fin 2) : AEStronglyMeasurable (Z p) P :=
    (Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hX i).aestronglyMeasurable)).sub aestronglyMeasurable_const
  have hz (p : Fin 2) : Integrable (fun ω => Real.exp ((2 * t) * Z p ω)) P ∧
      (∫ ω, Real.exp ((2 * t) * Z p ω) ∂P) ≤ 1 := by
    have hh := normalized_exponential_independent_sum_le_one
      (iIndepFun_gapParity_of_two_mul_add hind p) (fun i => hX i.val)
      (A.subtype (fun j => j % 2 = (p.val : ℤ))) (2 * t) q
      (fun i => hInt i.val) (fun i => hmgf i.val)
    have hs (ω : Ω) := sum_subtype_gapParity A p (fun i => X i ω)
    simp_rw [hs] at hh
    simpa only [Finset.card_subtype, Z, blockParityPart] using hh
  have hi := integrable_exp_mul_add_of_double_exponentials (hZm 0) (hZm 1) t
    (hz 0).1 (hz 1).1
  have he (ω) : Z 0 ω + Z 1 ω = (∑ i ∈ A, X i ω) - q * A.card := by
    dsimp [Z]
    have hs := sum_blockParityParts A (fun i => X i ω)
    have hc := card_blockParityParts A
    nlinarith [congrArg (fun r : ℝ => q * r) hc]
  have hmajor (ω) : Real.exp (t * (Z 0 ω + Z 1 ω)) ≤
      (Real.exp ((2 * t) * Z 0 ω) + Real.exp ((2 * t) * Z 1 ω)) / 2 := by
    have hs := sq_nonneg (Real.exp (t * Z 0 ω) - Real.exp (t * Z 1 ω))
    have hex (p : Fin 2) : Real.exp ((2 * t) * Z p ω) = Real.exp (t * Z p ω) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [mul_add, Real.exp_add, hex 0, hex 1]
    nlinarith
  have hb := integral_mono hi (((hz 0).1.add (hz 1).1).div_const 2) hmajor
  rw [integral_div] at hb
  simp only [Pi.add_apply] at hb
  rw [integral_add (hz 0).1 (hz 1).1] at hb
  have hle : (∫ ω, Real.exp (t * (Z 0 ω + Z 1 ω)) ∂P) ≤ 1 := by
    linarith [(hz 0).2, (hz 1).2]
  simpa only [he] using And.intro hi hle

/-- Chernoff bound for any finite set of parity-independent labels. -/
theorem parity_sum_probability_le_exp
    {X : ℤ → Ω → ℝ}
    (hind : ∀ p : Fin 2, iIndepFun (fun n : ℤ => X (2 * n + (p.val : ℤ))) P)
    (hX : ∀ i, AEMeasurable (X i) P) (A : Finset ℤ) {t q a : ℝ}
    (ht : 0 ≤ t)
    (hInt : ∀ i, Integrable (fun ω => Real.exp ((2 * t) * X i ω)) P)
    (hmgf : ∀ i, mgf (X i) P (2 * t) ≤ Real.exp ((2 * t) * q)) :
    P.real {ω | a * A.card < ∑ i ∈ A, X i ω} ≤
      Real.exp (-(t * (a - q)) * A.card) := by
  obtain ⟨hi, hb⟩ := normalized_exponential_parity_sum_le_one hind hX A t q hInt hmgf
  have hh := measure_ge_le_exp_mul_mgf (μ := P)
    (X := fun ω => (∑ i ∈ A, X i ω) - q * A.card) ((a - q) * A.card) ht hi
  have hs : {ω | a * A.card < ∑ i ∈ A, X i ω} ⊆
      {ω | (a - q) * A.card ≤ (∑ i ∈ A, X i ω) - q * A.card} := by
    intro ω hω
    dsimp at *
    linarith
  refine (measureReal_mono hs).trans (hh.trans ?_)
  have hb' := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-t * ((a - q) * A.card))).le
  have heq : -t * ((a - q) * (A.card : ℝ)) = -(t * (a - q)) * A.card := by ring
  simpa only [mgf, mul_one, heq] using hb'

/-- Finite exponential moments and a strict mean margin supply the positive
Chernoff parameter used for arbitrarily small time windows. -/
theorem exists_positive_mgf_rate_of_mean_lt {X : Ω → ℝ}
    (hInt : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) P)
    {q : ℝ} (hq : (∫ ω, X ω ∂P) < q) :
    ∃ t : ℝ, 0 < t ∧ mgf X P (2 * t) ≤ Real.exp ((2 * t) * q) := by
  have hset : integrableExpSet X P = univ := by
    ext t
    simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
    exact hInt t
  have hd : HasDerivAt (fun u : ℝ => mgf X P u - Real.exp (u * q))
      ((∫ ω, X ω ∂P) - q) 0 := by
    have hm := hasDerivAt_mgf (X := X) (μ := P) (t := 0) (by simp [hset])
    have he := ((hasDerivAt_id (0 : ℝ)).mul_const q).exp
    convert! hm.sub he using 1; simp
  have he := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds (sub_neg.mpr hq))
  obtain ⟨u, hu, hs⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioi 0).and he).exists
  have hu' : 0 < u := hu
  have hneg : mgf X P u - Real.exp (u * q) < 0 := by
    have hs' : u⁻¹ * (mgf X P u - Real.exp (u * q)) < 0 := by
      simpa using hs
    by_contra! hn
    have hh := mul_nonneg (inv_pos.mpr hu').le hn
    linarith
  refine ⟨u / 2, by positivity, ?_⟩
  have heq : 2 * (u / 2) = u := by ring
  rw [heq]
  linarith


/-- Common scalar law, all exponential moments, and a mean margin yield a
single almost-sure scale threshold for a countable family of finite blocks. -/
theorem ae_eventually_parity_block_sums_le
    {ι : Type*} [Countable ι] {X : ℤ → Ω → ℝ}
    (hind : ∀ p : Fin 2, iIndepFun (fun n : ℤ => X (2 * n + (p.val : ℤ))) P)
    (hlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : ∀ i t, Integrable (fun ω => Real.exp (t * X i ω)) P)
    (A : ℕ → ι → Finset ℤ)
    (hs : ∀ c : ℝ, 0 < c → Summable (fun kb : ℕ × ι =>
      Real.exp (-c * (A kb.1 kb.2).card)))
    {a : ℝ} (ha : (∫ ω, X 0 ω ∂P) < a) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b,
      (∑ i ∈ A k b, X i ω) ≤ a * (A k b).card := by
  let q : ℝ := ((∫ ω, X 0 ω ∂P) + a) / 2
  have hq : (∫ ω, X 0 ω ∂P) < q := by dsimp [q]; linarith
  have hqa : q < a := by dsimp [q]; linarith
  obtain ⟨t, ht, htm⟩ := exists_positive_mgf_rate_of_mean_lt (hInt 0) hq
  have hmgf (i : ℤ) : mgf (X i) P (2 * t) ≤ Real.exp ((2 * t) * q) := by
    rw [mgf_congr_of_identDistrib (X i) (X 0) (hlaw i)]
    exact htm
  have he := ae_eventually_all_blocks_of_summable_bound
    (fun k b => {ω | a * (A k b).card < ∑ i ∈ A k b, X i ω})
    (fun k b => Real.exp (-(t * (a - q)) * (A k b).card))
    (fun _ _ => (Real.exp_pos _).le)
    (hs (t * (a - q)) (mul_pos ht (sub_pos.mpr hqa)))
    (fun k b => parity_sum_probability_le_exp hind (fun i => (hlaw i).aemeasurable_fst)
      (A k b) ht.le (fun i => hInt i (2 * t)) hmgf)
  filter_upwards [he] with ω hω
  obtain ⟨K, hK⟩ := hω
  exact ⟨K, fun k hk b => not_lt.mp (hK k hk b)⟩


/-- Actual Bessel prefix controls satisfy the uniform Tsai block bound as
soon as their common mean is strictly below the prescribed block average. -/
theorem BrownianFamily.ae_eventually_tsai_besselPrefix_sums_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 1 < θ)
    (Q : ℤ → Time → Ω → ℝ) (hQa : ∀ i, StronglyAdapted F (Q i))
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i + 1) t ω - B i t ω) (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω)
    (T : Time) {a : ℝ}
    (ha : (∫ ω, besselPrefixSup (fun t => Q 0 t ω) 0 T ∂P) < a) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b : ℤ,
      (∑ i ∈ tsaiGapBlock θ (k + 2) b, besselPrefixSup (fun t => Q i t ω) 0 T) ≤
        a * (tsaiGapBlock θ (k + 2) b).card := by
  obtain ⟨hind, hlaw⟩ := hB.bessel_prefix_parity β hβ Q (fun i => (hQ i).mono fun _ h => h.1) T
  apply ae_eventually_parity_block_sums_le hind (fun i => hlaw i 0) ?_
    (fun k b => tsaiGapBlock θ (k + 2) b)
    (fun c hc => summable_exp_neg_tsaiGapBlock_card hθ hc) ha
  intro i t
  apply (hB.integrable_exp_besselPrefix hβ i (Q i) (hQa i) (hQ i) T t).congr
  filter_upwards [hQ i] with ω hq
  rw [besselPrefixSup_zero_eq_compactPrefixAbs hq.1.2.1 T]

/-- An explicit deterministic full-horizon constant for (8.33c). -/
theorem BrownianFamily.ae_eventually_tsai_besselPrefix_full_bound
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 1 < θ)
    (Q : ℤ → Time → Ω → ℝ) (hQa : ∀ i, StronglyAdapted F (Q i))
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i + 1) t ω - B i t ω) (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω)
    (T : Time) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b : ℤ,
      (∑ i ∈ tsaiGapBlock θ (k + 2) b, besselPrefixSup (fun t => Q i t ω) 0 T) ≤
        (4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) +
          Real.sqrt (2 * β * (T : ℝ)) + 1) * (tsaiGapBlock θ (k + 2) b).card := by
  apply hB.ae_eventually_tsai_besselPrefix_sums_le hβ hθ Q hQa hQ T
  have he : (fun ω => besselPrefixSup (fun t => Q 0 t ω) 0 T) =ᵐ[P]
      (fun ω => compactPrefixAbs (fun t => Q 0 t ω) T) := by
    filter_upwards [hQ 0] with ω hq
    exact besselPrefixSup_zero_eq_compactPrefixAbs hq.1.2.1 T
  rw [integral_congr_ae he]
  linarith [(hB.integral_besselPrefix_le hβ 0 (Q 0) (hQa 0) (hQ 0) T).2]

/-- The freely optimized Brownian prefix estimate is the Gaussian tail. -/
theorem BrownianFamily.compactPrefixAbs_gaussian_probability_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) {T : Time} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ compactPrefixAbs (fun t => B i t ω) T} ≤
      2 * Real.exp (-r ^ 2 / (2 * (T : ℝ))) := by
  have hh := hB.compactPrefixAbs_probability_le i T hr (r / (T : ℝ))
  have hT' : (T : ℝ) ≠ 0 := ne_of_gt (show 0 < (T : ℝ) from hT)
  convert hh using 1
  congr 2
  field_simp
  ring

/-- At threshold `2 sqrt(T) sqrt(n)`, the union of at most `n+1` Brownian
vertex maxima has probability at most `2 exp(-n)`. -/
theorem BrownianFamily.block_max_probability_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {T : Time} (hT : 0 < T) (V : Finset ℤ) (n : ℕ) (hV : V.card ≤ n + 1) :
    P.real {ω | ∃ i ∈ V, 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) <
      compactPrefixAbs (fun t => B i t ω) T} ≤ 2 * Real.exp (-(n : ℝ)) := by
  have ht : 0 < (T : ℝ) := hT
  have hr : 0 ≤ 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) := by positivity
  have hscalar (i : ℤ) : P.real {ω | 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) <
      compactPrefixAbs (fun t => B i t ω) T} ≤ 2 * Real.exp (-2 * (n : ℝ)) := by
    have hh := hB.compactPrefixAbs_gaussian_probability_le i hT hr
    have hs : -(2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ)) ^ 2 / (2 * (T : ℝ)) =
        -2 * (n : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp
    rw [hs] at hh
    apply (measureReal_mono (s₁ := {ω | 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) <
      compactPrefixAbs (fun t => B i t ω) T}) (s₂ := {ω | 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) ≤
      compactPrefixAbs (fun t => B i t ω) T}) ?_).trans hh
    intro ω hω
    exact (show 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) <
      compactPrefixAbs (fun t => B i t ω) T from hω).le
  have he : {ω | ∃ i ∈ V, 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) <
      compactPrefixAbs (fun t => B i t ω) T} =
      ⋃ i ∈ V, {ω | 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) <
        compactPrefixAbs (fun t => B i t ω) T} := by ext ω; simp
  rw [he]
  calc
    _ ≤ ∑ i ∈ V, P.real {ω | 2 * Real.sqrt (T : ℝ) * Real.sqrt (n : ℝ) <
        compactPrefixAbs (fun t => B i t ω) T} := measureReal_biUnion_finset_le _ _
    _ ≤ (V.card : ℝ) * (2 * Real.exp (-2 * (n : ℝ))) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun i _ => hscalar i)
    _ ≤ ((n : ℝ) + 1) * (2 * Real.exp (-2 * (n : ℝ))) := by
      gcongr
      exact_mod_cast hV
    _ ≤ Real.exp (n : ℝ) * (2 * Real.exp (-2 * (n : ℝ))) := by
      gcongr
      exact Real.add_one_le_exp _
    _ = 2 * Real.exp (-(n : ℝ)) := by
      rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]
      congr 2
      ring


omit [IsProbabilityMeasure P] in
/-- Finitely many almost-sure scale thresholds can be chosen uniformly. -/
theorem ae_uniform_eventually_finite_blocks {J ι : Type*} [Fintype J]
    (R : J → ℕ → ι → Ω → Prop)
    (hR : ∀ j, ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b, R j k b ω) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b, ∀ j, R j k b ω := by
  classical
  filter_upwards [ae_all_iff.mpr hR] with ω hω
  choose K hK using hω
  refine ⟨Finset.univ.sup K, ?_⟩
  intro k hk b j
  exact hK j k ((Finset.le_sup (f := K) (Finset.mem_univ j)).trans hk) b

/-- A supplied summable exponential cardinal bound controls all finite
Brownian vertex blocks at once. -/
theorem BrownianFamily.ae_eventually_block_max_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {ι : Type*} [Countable ι] {T : Time} (hT : 0 < T)
    (V : ℕ → ι → Finset ℤ) (n : ℕ → ι → ℕ)
    (hV : ∀ k b, (V k b).card ≤ n k b + 1)
    (hs : Summable (fun kb : ℕ × ι => Real.exp (-(n kb.1 kb.2 : ℝ)))) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b, ∀ i ∈ V k b,
      compactPrefixAbs (fun t => B i t ω) T ≤
        2 * Real.sqrt (T : ℝ) * Real.sqrt (n k b : ℝ) := by
  have he := ae_eventually_all_blocks_of_summable_bound
    (fun k b => {ω | ∃ i ∈ V k b, 2 * Real.sqrt (T : ℝ) * Real.sqrt (n k b : ℝ) <
      compactPrefixAbs (fun t => B i t ω) T})
    (fun k b => 2 * Real.exp (-(n k b : ℝ)))
    (fun _ _ => by positivity) (hs.mul_left 2)
    (fun k b => hB.block_max_probability_le hT (V k b) (n k b) (hV k b))
  filter_upwards [he] with ω hω
  obtain ⟨K, hK⟩ := hω
  refine ⟨K, ?_⟩
  intro k hk b i hi
  by_contra! hh
  exact hK k hk b ⟨i, hi, hh⟩

/-- Inclusive endpoint blocks have one more vertex than gap labels. -/
theorem tsai_vertex_card {θ : ℝ} (hθ : 1 < θ) (k : ℕ) (b : ℤ) :
    (Finset.Icc (tsaiBlockBoundary θ (k + 2) b)
      (tsaiBlockBoundary θ (k + 2) (b + 1))).card =
        (tsaiGapBlock θ (k + 2) b).card + 1 := by
  have hm : tsaiBlockBoundary θ (k + 2) b ≤ tsaiBlockBoundary θ (k + 2) (b + 1) :=
    (tsaiBlockBoundary_strictMono hθ (by omega)).monotone (by omega)
  rw [Int.card_Icc, tsaiGapBlock, Int.card_Ico]
  omega

/-- The actual Brownian maximum bound (8.33d), simultaneously over all
spatial blocks after one random scale threshold. -/
theorem BrownianFamily.ae_eventually_tsai_block_max_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {θ : ℝ} (hθ : 1 < θ) {T : Time} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b : ℤ,
      ∀ i ∈ Finset.Icc (tsaiBlockBoundary θ (k + 2) b)
        (tsaiBlockBoundary θ (k + 2) (b + 1)),
      compactPrefixAbs (fun t => B i t ω) T ≤
        2 * Real.sqrt (T : ℝ) * Real.sqrt ((tsaiGapBlock θ (k + 2) b).card : ℝ) := by
  apply hB.ae_eventually_block_max_le hT
    (fun k b => Finset.Icc (tsaiBlockBoundary θ (k + 2) b)
      (tsaiBlockBoundary θ (k + 2) (b + 1)))
    (fun k b => (tsaiGapBlock θ (k + 2) b).card)
    (fun k b => (tsai_vertex_card hθ k b).le)
  simpa using summable_exp_neg_tsaiGapBlock_card (c := 1) hθ (by norm_num)

/-- The explicit square-root mean cap is enough for the small-window
block estimate (8.33b). -/
theorem BrownianFamily.ae_eventually_tsai_besselPrefix_small_bound
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 1 < θ)
    (Q : ℤ → Time → Ω → ℝ) (hQa : ∀ i, StronglyAdapted F (Q i))
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i + 1) t ω - B i t ω) (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω)
    (h : Time) {a : ℝ}
    (ha : 4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) +
      Real.sqrt (2 * β * (h : ℝ)) < a) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b : ℤ,
      (∑ i ∈ tsaiGapBlock θ (k + 2) b, besselPrefixSup (fun t => Q i t ω) 0 h) ≤
        a * (tsaiGapBlock θ (k + 2) b).card := by
  apply hB.ae_eventually_tsai_besselPrefix_sums_le hβ hθ Q hQa hQ h
  have he : (fun ω => besselPrefixSup (fun t => Q 0 t ω) 0 h) =ᵐ[P]
      (fun ω => compactPrefixAbs (fun t => Q 0 t ω) h) := by
    filter_upwards [hQ 0] with ω hq
    exact besselPrefixSup_zero_eq_compactPrefixAbs hq.1.2.1 h
  rw [integral_congr_ae he]
  exact (hB.integral_besselPrefix_le hβ 0 (Q 0) (hQa 0) (hQ 0) h).2.trans_lt ha


/-- The common explicit mean cap tends to zero, independently of the
particular restart time or representative of the Bessel paths. -/
theorem bessel_prefix_mean_cap_tendsto_zero (β : ℝ) :
    Tendsto (fun h : Time => 4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) +
      Real.sqrt (2 * β * (h : ℝ))) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun h : Time => 4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) +
      Real.sqrt (2 * β * (h : ℝ))) := by fun_prop
  simpa using hc.tendsto (0 : Time)

/-- Every positive target average admits a deterministic positive time
window small enough for the strict mean margin. -/
theorem exists_small_bessel_prefix_horizon (β : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ δ : Time, 0 < δ ∧ ∀ h : Time, h ≤ δ →
      4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) +
        Real.sqrt (2 * β * (h : ℝ)) < a := by
  have he := (bessel_prefix_mean_cap_tendsto_zero β).eventually (gt_mem_nhds ha)
  obtain ⟨ε, hε, hεprop⟩ := Metric.eventually_nhds_iff.mp he
  let δ : Time := ⟨ε / 2, by positivity⟩
  refine ⟨δ, by change (0 : ℝ) < ε / 2; positivity, ?_⟩
  intro h hh
  apply hεprop
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg h.coe_nonneg]
  have hh' : (h : ℝ) ≤ ε / 2 := hh
  linarith

/-- The three block estimates hold on one almost-sure event, with one
random threshold uniform over finitely many deterministic restarts.
`Q` is an actual family driven by the corresponding shifted original
Brownian increments. -/
theorem BrownianFamily.ae_tsai_block_controls
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {J : Type*} [Fintype J] {β θ a : ℝ} (hβ : 0 ≤ β) (hθ : 1 < θ)
    (s : J → Time) (Q : J → ℤ → Time → Ω → ℝ)
    (hQa : ∀ j i, StronglyAdapted (brownianShiftFiltration F (s j)) (Q j i))
    (hQ : ∀ j i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B (s j) (i + 1) t ω - brownianShift B (s j) i t ω)
      (fun t => Q j i t ω) ∧ ∀ t, 0 < t → 0 < Q j i t ω)
    (h T : Time) (hT : 0 < T)
    (hsmall : 4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) +
      Real.sqrt (2 * β * (h : ℝ)) < a) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ b : ℤ,
      (∀ j, (∑ i ∈ tsaiGapBlock θ (k + 2) b,
          besselPrefixSup (fun t => Q j i t ω) 0 h) ≤
        a * (tsaiGapBlock θ (k + 2) b).card) ∧
      (∀ j, (∑ i ∈ tsaiGapBlock θ (k + 2) b,
          besselPrefixSup (fun t => Q j i t ω) 0 T) ≤
        (4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) +
          Real.sqrt (2 * β * (T : ℝ)) + 1) * (tsaiGapBlock θ (k + 2) b).card) ∧
      (∀ i ∈ Finset.Icc (tsaiBlockBoundary θ (k + 2) b)
        (tsaiBlockBoundary θ (k + 2) (b + 1)),
        compactPrefixAbs (fun t => B i t ω) T ≤
          2 * Real.sqrt (T : ℝ) * Real.sqrt ((tsaiGapBlock θ (k + 2) b).card : ℝ)) := by
  have hs := ae_uniform_eventually_finite_blocks
    (fun j k b ω => (∑ i ∈ tsaiGapBlock θ (k + 2) b,
      besselPrefixSup (fun t => Q j i t ω) 0 h) ≤ a * (tsaiGapBlock θ (k + 2) b).card)
    (fun j => (hB.deterministicShift (s j)).ae_eventually_tsai_besselPrefix_small_bound
      hβ hθ (Q j) (hQa j) (hQ j) h hsmall)
  have hf := ae_uniform_eventually_finite_blocks
    (fun j k b ω => (∑ i ∈ tsaiGapBlock θ (k + 2) b,
      besselPrefixSup (fun t => Q j i t ω) 0 T) ≤
      (4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) +
        Real.sqrt (2 * β * (T : ℝ)) + 1) * (tsaiGapBlock θ (k + 2) b).card)
    (fun j => (hB.deterministicShift (s j)).ae_eventually_tsai_besselPrefix_full_bound
      hβ hθ (Q j) (hQa j) (hQ j) T)
  filter_upwards [hs, hf, hB.ae_eventually_tsai_block_max_le hθ hT] with ω hs hf hb
  obtain ⟨Ks, hKs⟩ := hs
  obtain ⟨Kf, hKf⟩ := hf
  obtain ⟨Kb, hKb⟩ := hb
  refine ⟨max Ks (max Kf Kb), ?_⟩
  intro k hk b
  refine ⟨hKs k ((le_max_left _ _).trans hk) b,
    hKf k ((le_max_left Kf Kb).trans ((le_max_right _ _).trans hk)) b,
    hKb k ((le_max_right Kf Kb).trans ((le_max_right _ _).trans hk)) b⟩


/-- The simultaneous block event for (8.33b), (8.33c), and (8.33d).
The scale parameter `k` denotes the physical scale `k+2`. -/
def TsaiBlockControls {J : Type*} (θ β a : ℝ) (h T : Time)
    (Q : J → ℤ → Time → Ω → ℝ) (B : Particles Ω) (ω : Ω) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ b : ℤ,
    (∀ j, (∑ i ∈ tsaiGapBlock θ (k + 2) b,
      besselPrefixSup (fun t => Q j i t ω) 0 h) ≤
      a * (tsaiGapBlock θ (k + 2) b).card) ∧
    (∀ j, (∑ i ∈ tsaiGapBlock θ (k + 2) b,
      besselPrefixSup (fun t => Q j i t ω) 0 T) ≤
      (4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) +
        Real.sqrt (2 * β * (T : ℝ)) + 1) * (tsaiGapBlock θ (k + 2) b).card) ∧
    (∀ i ∈ Finset.Icc (tsaiBlockBoundary θ (k + 2) b)
      (tsaiBlockBoundary θ (k + 2) (b + 1)),
      compactPrefixAbs (fun t => B i t ω) T ≤
        2 * Real.sqrt (T : ℝ) * Real.sqrt ((tsaiGapBlock θ (k + 2) b).card : ℝ))

/-- The stochastic Step 2 controls exist from the actual Brownian family.
All exponential moments, common laws, parity independence, and block
summability are discharged. The deterministic positive window `δ` works
for every supplied finite collection of deterministic restart times. For
each chosen window length, all blocks and restarts share one AE event. -/
theorem BrownianFamily.exists_tsai_block_control_family
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {J : Type*} [Fintype J] (β : ℝ) (hβ : 1 ≤ β) {θ : ℝ} (hθ : 1 < θ)
    (s : J → Time) (T : Time) (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    ∃ δ : Time, 0 < δ ∧ ∃ Q : J → ℤ → Time → Ω → ℝ,
      (∀ j i, StronglyAdapted (brownianShiftFiltration F (s j)) (Q j i)) ∧
      (∀ᵐ ω ∂P, ∀ j i, NonnegativeReciprocalPath β
        (fun t => brownianShift B (s j) (i + 1) t ω - brownianShift B (s j) i t ω)
        (fun t => Q j i t ω) ∧ ∀ t, 0 < t → 0 < Q j i t ω) ∧
      ∀ h : Time, h ≤ δ → ∀ᵐ ω ∂P, TsaiBlockControls θ β a h T Q B ω := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_bessel_prefix_horizon β ha
  obtain ⟨Q, hQa, hQ, _⟩ := hB.exists_countable_shifted_bessel_gaps β hβ s
  have hQ' : ∀ᵐ ω ∂P, ∀ j i, NonnegativeReciprocalPath β
      (fun t => brownianShift B (s j) (i + 1) t ω - brownianShift B (s j) i t ω)
      (fun t => Q j i t ω) ∧ ∀ t, 0 < t → 0 < Q j i t ω := by
    simpa only [brownianShift] using hQ
  refine ⟨δ, hδ, Q, hQa, hQ', ?_⟩
  intro h hh
  exact hB.ae_tsai_block_controls (by linarith) hθ s Q hQa
    (fun j i => hQ'.mono fun ω hω => hω j i) h T hT (hsmall h hh)

end
end InfiniteDyson
