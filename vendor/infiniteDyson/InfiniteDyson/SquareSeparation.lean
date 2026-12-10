module

public import InfiniteDyson.RootConfiguration
public import InfiniteDyson.ParameterBounds
public import InfiniteDyson.TheoremA

/-! The vanishing Gaussian defect in Lemma 4.2 of Assiotis–Li,
arXiv:2609.26386v1, §4. The compact annulus argument is expressed by removing
finitely many ordered reciprocal coordinates, an equivalent tail cutoff. -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped BigOperators ENNReal Topology

namespace InfiniteDyson

noncomputable section

/-- The finite reciprocal-square head used in the escape-of-mass identity. -/
def squareHead {b : ℝ} (v : ExtendedInitial b) (m : ℕ) : ℝ :=
  (∑ j ∈ range m, v.posTail.value j ^ 2) + (∑ j ∈ range m, v.negTail.value j ^ 2)

theorem tailSquaresFrom_add_gamma2 {b : ℝ} (v : ExtendedInitial b) (m : ℕ) :
    v.tailSquaresFrom m + v.gamma2 = v.delta - squareHead v m := by
  have hp := v.posTail.squareSummable.sum_add_tsum_nat_add m
  have hn := v.negTail.squareSummable.sum_add_tsum_nat_add m
  unfold ExtendedInitial.tailSquaresFrom ExtendedInitial.gamma2 ExtendedInitial.tailSquares squareHead
  linarith only [hp, hn]

/-- Equation (4.2) with a finite ordered-coordinate cutoff: the escaping tail
converges to the limiting tail plus the Gaussian defect. -/
theorem tendsto_tailSquaresFrom_of_embedded {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (m : ℕ) :
    Tendsto (fun n => (u n).tailSquaresFrom m) atTop (𝓝 (v.tailSquaresFrom m + v.gamma2)) := by
  have hhead : Tendsto (fun n => squareHead (u n) m) atTop (𝓝 (squareHead v m)) :=
    (tendsto_finsetSum (range m) (fun j _ => (h.1 j).pow 2)).add
      (tendsto_finsetSum (range m) (fun j _ => (h.2.1 j).pow 2))
  convert h.2.2.2.2.2.2.sub hhead using 1
  · funext n
    have hh := tailSquaresFrom_add_gamma2 (u n) m
    rw [hzero n, add_zero] at hh
    exact hh
  · exact congrArg (fun z : ℝ => 𝓝 z) (tailSquaresFrom_add_gamma2 v m)

/-- The separation integrand, extended by zero at the two excluded points. -/
def squareSeparationWeight (x y : ℝ) : ℝ≥0∞ :=
  {y : ℝ | y ≠ x ∧ y ≠ -x}.indicator (fun y => ENNReal.ofReal |y ^ 2 - x ^ 2|⁻¹) y

theorem squareSeparation_eq_lintegral_weight (ξ : Configuration) (x : ℝ) :
    squareSeparation ξ x = ∫⁻ y, squareSeparationWeight x y ∂ξ.mass := by
  unfold squareSeparation squareSeparationWeight
  rw [lintegral_indicator]
  exact ((measurableSet_singleton x).compl).inter ((measurableSet_singleton (-x)).compl)

/-- Beyond the reference root, the separation integrand dominates reciprocal squares. -/
theorem reciprocal_sq_le_squareSeparationWeight {x y : ℝ} (hxy : |x| < |y|) :
    ENNReal.ofReal (y ^ 2)⁻¹ ≤ squareSeparationWeight x y := by
  have hy : 0 < y ^ 2 := by nlinarith [sq_abs y, abs_nonneg x]
  have hden : 0 < y ^ 2 - x ^ 2 := by
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
  have hex : y ≠ x ∧ y ≠ -x := by
    constructor <;> intro hh <;> simp [hh] at hxy
  unfold squareSeparationWeight
  rw [indicator_of_mem (show y ∈ {z : ℝ | z ≠ x ∧ z ≠ -x} from hex), abs_of_pos hden]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hden (by nlinarith [sq_nonneg x]))

/-- Removing a finite number of nonnegative summands can only decrease an ENNReal series. -/
theorem ennreal_tsum_nat_add_le (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' j, f (j + m)) ≤ ∑' j, f j :=
  ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h) f

/-- The signed reciprocal counting measures form a submeasure of the root measure. -/
theorem tailCountingMeasure_le_rootMeasure {b : ℝ} (v : ExtendedInitial b) :
    v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) ≤ v.rootMeasure := by
  let H : Measure ℝ :=
    (↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
      (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) +
      (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j))
  calc
    _ ≤ H + (v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1)) := le_add_of_nonneg_left bot_le
    _ = _ := by
      simp only [H, ExtendedInitial.rootMeasure, ReciprocalTail.countingMeasure, one_mul, neg_one_mul]
      ac_rfl

/-- Each positive reciprocal coordinate contributes an atom of its encoded root measure. -/
theorem reciprocalTail_hasAtom {b : ℝ} (v : ExtendedInitial b) (sign : ℝ)
    (hsign : sign = 1 ∨ sign = -1) (j : ℕ)
    (hj : 0 < (if sign = 1 then v.posTail else v.negTail).value j) :
    v.rootConfiguration.HasAtom (sign * ((if sign = 1 then v.posTail else v.negTail).value j)⁻¹) := by
  let a := if sign = 1 then v.posTail else v.negTail
  have htail : a.countingMeasure sign ≤ v.rootMeasure := by
    rcases hsign with rfl | rfl
    · simpa only [a, ite_eq_left rfl] using
        ((le_add_of_nonneg_right bot_le : v.posTail.countingMeasure 1 ≤
          v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1)).trans (tailCountingMeasure_le_rootMeasure v))
    · simpa only [a, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)] using
        ((le_add_of_nonneg_left bot_le : v.negTail.countingMeasure (-1) ≤
          v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1)).trans (tailCountingMeasure_le_rootMeasure v))
  have hja : 0 < a.value j := hj
  have hdirac : Measure.dirac (sign * (a.value j)⁻¹) ≤ a.countingMeasure sign := by
    simpa only [ReciprocalTail.countingMeasure, ite_eq_left hja] using
      (Measure.le_sum (fun k => if 0 < a.value k then Measure.dirac (sign * (a.value k)⁻¹) else 0) j)
  have hm := (hdirac.trans htail) {sign * (a.value j)⁻¹}
  change 0 < v.rootMeasure {sign * (a.value j)⁻¹}
  exact lt_of_lt_of_le (by simp) hm

/-- A tail of signed reciprocal coordinates is dominated by the separation integral
when its roots lie farther from the origin than the reference point. -/
theorem ReciprocalTail.squareSumFrom_le_separationIntegral {b : ℝ} (a : ReciprocalTail b)
    {sign : ℝ} (hsign : |sign| = 1) (x : ℝ) (m : ℕ)
    (hfar : ∀ j ≥ m, 0 < a.value j → |x| < (a.value j)⁻¹) :
    ENNReal.ofReal (∑' j, a.value (j + m) ^ 2) ≤
      ∫⁻ y, squareSeparationWeight x y ∂a.countingMeasure sign := by
  have hsum : (∫⁻ y, squareSeparationWeight x y ∂a.countingMeasure sign) =
      ∑' j, if 0 < a.value j then squareSeparationWeight x (sign * (a.value j)⁻¹) else 0 := by
    unfold countingMeasure
    rw [lintegral_sum_measure]
    apply tsum_congr
    intro j
    split_ifs <;> simp
  rw [hsum, ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _)
    (a.squareSummable.comp_injective (fun i j h => Nat.add_right_cancel h))]
  calc
    _ ≤ ∑' j, if 0 < a.value (j + m) then
        squareSeparationWeight x (sign * (a.value (j + m))⁻¹) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro j
      by_cases hj : 0 < a.value (j + m)
      · rw [ite_eq_left hj]
        have hroot : |x| < |sign * (a.value (j + m))⁻¹| := by
          rw [a.abs_root hsign]
          exact hfar _ (Nat.le_add_left m j) hj
        have hs : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
        have he : ((sign * (a.value (j + m))⁻¹) ^ 2)⁻¹ = a.value (j + m) ^ 2 := by
          rw [mul_pow, hs, one_mul, inv_pow, inv_inv]
        simpa only [he] using reciprocal_sq_le_squareSeparationWeight hroot
      · have hz : a.value (j + m) = 0 := le_antisymm (le_of_not_gt hj) (a.nonneg _)
        simp [hz]
    _ ≤ _ := ennreal_tsum_nat_add_le
      (fun j => if 0 < a.value j then squareSeparationWeight x (sign * (a.value j)⁻¹) else 0) m

/-- The tail comparison in the proof of Lemma 4.2 (source lines 900–903),
with an ordered-coordinate cutoff. -/
theorem tailSquaresFrom_le_squareSeparation {b : ℝ} (v : ExtendedInitial b)
    (ξ : Configuration) (hmass : v.rootMeasure = ξ.mass) (x : ℝ) (m : ℕ)
    (hp : ∀ j ≥ m, 0 < v.posTail.value j → |x| < (v.posTail.value j)⁻¹)
    (hn : ∀ j ≥ m, 0 < v.negTail.value j → |x| < (v.negTail.value j)⁻¹) :
    ENNReal.ofReal (v.tailSquaresFrom m) ≤ squareSeparation ξ x := by
  rw [ExtendedInitial.tailSquaresFrom, ENNReal.ofReal_add
    (tsum_nonneg (fun _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _))]
  calc
    _ ≤ (∫⁻ y, squareSeparationWeight x y ∂v.posTail.countingMeasure 1) +
        ∫⁻ y, squareSeparationWeight x y ∂v.negTail.countingMeasure (-1) :=
      add_le_add (v.posTail.squareSumFrom_le_separationIntegral (by norm_num) x m hp)
        (v.negTail.squareSumFrom_le_separationIntegral (by norm_num) x m hn)
    _ = ∫⁻ y, squareSeparationWeight x y
        ∂(v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1)) :=
      (lintegral_add_measure _ _ _).symm
    _ ≤ ∫⁻ y, squareSeparationWeight x y ∂v.rootMeasure :=
      lintegral_mono' (tailCountingMeasure_le_rootMeasure v) (fun _ => le_rfl)
    _ = _ := by rw [hmass, squareSeparation_eq_lintegral_weight]

/-- The root-matching input used in the contradiction argument of Lemma 4.2. -/
def ArbitrarilyFarMatchedAtoms (ξN : ℕ → Configuration) : Prop :=
  ∀ R : ℝ, ∃ x : ℝ, ∃ xN : ℕ → ℝ,
    R < |x| ∧ Tendsto xN atTop (𝓝 x) ∧ ∀ᶠ N in atTop, (ξN N).HasAtom (xN N)

/-- Conditional no-defect statement: coordinate convergence, embedded approximants,
and arbitrarily far matched roots discharge the square-separation contradiction. -/
theorem gamma2_eq_zero_of_matchedAtoms {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v)
    (hzero : ∀ n, (u n).gamma2 = 0) (hmass : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsep : UniformSquareSeparation ξN) (hmatched : ArbitrarilyFarMatchedAtoms ξN) :
    v.gamma2 = 0 := by
  by_contra hne
  have hγ : 0 < v.gamma2 := lt_of_le_of_ne v.gamma2_nonneg (Ne.symm hne)
  obtain ⟨e, heanti, henn, hezero, he⟩ := hsep
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hezero.eventually (Iio_mem_nhds (half_pos hγ)))
  let R := max R₀ 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have heR : e R < v.gamma2 / 2 := hR₀ R (by dsimp only [R]; linarith [le_max_left R₀ 0])
  obtain ⟨x, xN, hx, hxN, hatom⟩ := hmatched (2 * R)
  have hx0 : 0 < |x| := by linarith
  have hhalf : 0 ≤ |x| / 2 := by positivity
  have hehalf : e (|x| / 2) < v.gamma2 / 2 := by
    apply (heanti (show R ∈ Set.Ici 0 from hR.le) hhalf (by linarith)).trans_lt heR
  let B := |x| + 2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBp : 0 < B⁻¹ := inv_pos.mpr hB
  have hmp : ∀ᶠ m in atTop, v.posTail.value m < B⁻¹ :=
    ((tendsto_abs_of_summable_sq v.posTail.squareSummable).eventually (Iio_mem_nhds hBp)).mono
      (fun m hm => (le_abs_self _).trans_lt hm)
  have hmn : ∀ᶠ m in atTop, v.negTail.value m < B⁻¹ :=
    ((tendsto_abs_of_summable_sq v.negTail.squareSummable).eventually (Iio_mem_nhds hBp)).mono
      (fun m hm => (le_abs_self _).trans_lt hm)
  obtain ⟨m, hpm, hnm⟩ := (hmp.and hmn).exists
  have habs := continuous_abs.continuousAt.tendsto.comp hxN
  have hsmall : ∀ᶠ N in atTop, (u N).tailSquaresFrom m ≤ e (|x| / 2) := by
    filter_upwards [hatom, habs.eventually (Ioi_mem_nhds (by linarith : |x| / 2 < |x|)),
      habs.eventually (Iio_mem_nhds (by dsimp only [B]; linarith : |x| < B)),
      (h.1 m).eventually (Iio_mem_nhds hpm), (h.2.1 m).eventually (Iio_mem_nhds hnm)]
      with N hNat hNhalf hNB hNp hNn
    have htail := tailSquaresFrom_le_squareSeparation (u N) (ξN N) (hmass N) (xN N) m
      (fun j hj hjpos => hNB.trans ((lt_inv_comm₀ hB hjpos).mpr
        (((u N).posTail.ordered hj).trans_lt hNp)))
      (fun j hj hjpos => hNB.trans ((lt_inv_comm₀ hB hjpos).mpr
        (((u N).negTail.ordered hj).trans_lt hNn)))
    have hbound : ENNReal.ofReal ((u N).tailSquaresFrom m) ≤ ENNReal.ofReal (e (|x| / 2)) :=
      htail.trans ((he N (xN N) hNat).trans (ENNReal.ofReal_le_ofReal
        (heanti hhalf (abs_nonneg _) hNhalf.le)))
    exact (ENNReal.ofReal_le_ofReal_iff (henn _ hhalf)).mp hbound
  have hlim := le_of_tendsto (tendsto_tailSquaresFrom_of_embedded h hzero m) hsmall
  have htailnn : 0 ≤ v.tailSquaresFrom m :=
    add_nonneg (tsum_nonneg (fun _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _))
  linarith

/-- A nonterminating limiting reciprocal tail supplies arbitrarily far matched atoms. -/
theorem arbitrarilyFarMatchedAtoms_of_tail {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hmass : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (hnot : ¬ ∀ᶠ j in atTop, (if sign = 1 then v.posTail else v.negTail).value j = 0) :
    ArbitrarilyFarMatchedAtoms ξN := by
  let a := if sign = 1 then v.posTail else v.negTail
  let aN : ℕ → ReciprocalTail b := fun N => if sign = 1 then (u N).posTail else (u N).negTail
  have hcoord (j : ℕ) : Tendsto (fun N => (aN N).value j) atTop (𝓝 (a.value j)) := by
    rcases hsign with rfl | rfl
    · simpa [a, aN] using h.1 j
    · simpa only [a, aN, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)] using h.2.1 j
  have hsabs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  intro R
  let B := max R 0 + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hRB : R < B := by dsimp only [B]; linarith [le_max_left R 0]
  have hf : ∃ᶠ j in atTop, a.value j ≠ 0 := Filter.not_eventually.mp hnot
  have hsmall : ∀ᶠ j in atTop, a.value j < B⁻¹ :=
    ((tendsto_abs_of_summable_sq a.squareSummable).eventually
      (Iio_mem_nhds (inv_pos.mpr hB))).mono (fun j hj => (le_abs_self _).trans_lt hj)
  obtain ⟨j, hj, hjsmall⟩ := (hf.and_eventually hsmall).exists
  have hjpos : 0 < a.value j := lt_of_le_of_ne (a.nonneg j) (Ne.symm hj)
  let x := sign * (a.value j)⁻¹
  let xN : ℕ → ℝ := fun N => sign * ((aN N).value j)⁻¹
  refine ⟨x, xN, ?_, ?_, ?_⟩
  · dsimp only [x]
    rw [a.abs_root hsabs]
    exact hRB.trans ((lt_inv_comm₀ hB hjpos).mpr hjsmall)
  · exact ((hcoord j).inv₀ hj).const_mul sign
  · filter_upwards [(hcoord j).eventually (Ioi_mem_nhds hjpos)] with N hN
    change 0 < (ξN N).mass {sign * ((aN N).value j)⁻¹}
    rw [← hmass N]
    exact reciprocalTail_hasAtom (u N) sign hsign j hN

/-- Infinite limiting root configurations have arbitrarily far matched atoms;
parameter convergence itself provides the matching reciprocal coordinates. -/
theorem arbitrarilyFarMatchedAtoms_of_infinite {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration}
    (h : ExtendedInitial.Converges u v) (hmass : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hroot : v.rootMeasure = ξ.mass) (hInfinite : ξ.Infinite) :
    ArbitrarilyFarMatchedAtoms ξN := by
  by_cases hp : ∀ᶠ j in atTop, v.posTail.value j = 0
  · have hn : ¬ ∀ᶠ j in atTop, v.negTail.value j = 0 := by
      intro hn
      have hfin := v.rootMeasure_univ_lt_top_of_eventually_zero hp hn
      rw [hroot, hInfinite] at hfin
      exact lt_irrefl _ hfin
    apply arbitrarilyFarMatchedAtoms_of_tail h hmass (-1) (Or.inr rfl)
    simpa only [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)] using hn
  · apply arbitrarilyFarMatchedAtoms_of_tail h hmass 1 (Or.inl rfl)
    simpa using hp




theorem gamma2_eq_zero_of_uniformSquareSeparation {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ N, (u N).IsEmbedding (ξN N).mass (r N))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsep : UniformSquareSeparation ξN) : v.gamma2 = 0 :=
  gamma2_eq_zero_of_matchedAtoms h (fun N => (hemb N).2.2) (fun N => (hemb N).1) hsep
    (arbitrarilyFarMatchedAtoms_of_infinite h (fun N => (hemb N).1) hroot hInfinite)

/-- The root tuple is consequently the zero-defect embedding of its limiting configuration. -/
theorem isEmbedding_of_uniformSquareSeparation {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ N, (u N).IsEmbedding (ξN N).mass (r N))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsep : UniformSquareSeparation ξN) :
    v.IsEmbedding ξ.mass v.gamma1 :=
  ⟨hroot, rfl, gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep⟩

/-- The final assertion of source Lemma 4.2, including the limiting reciprocal
parameter prescribed in Theorem 4.1. -/
theorem isEmbedding_limit_of_uniformSquareSeparation {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {rN : ℕ → ℝ} {r : ℝ}
    (hemb : ∀ N, (u N).IsEmbedding (ξN N).mass (rN N))
    (h : ExtendedInitial.Converges u v) (hr : Tendsto rN atTop (𝓝 r))
    (hroot : v.rootMeasure = ξ.mass) (hInfinite : ξ.Infinite)
    (hsep : UniformSquareSeparation ξN) : v.IsEmbedding ξ.mass r := by
  have hgamma : Tendsto rN atTop (𝓝 v.gamma1) := by
    have heq : (fun N => (u N).gamma1) = rN := funext fun N => (hemb N).2.1
    simpa only [heq] using h.2.2.2.2.2.1
  exact ⟨hroot, tendsto_nhds_unique hgamma hr,
    gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep⟩



theorem gamma2_eq_zero_of_theoremAPaths_hypotheses {b : ℝ}
    {v : ExtendedInitial b} {u : ℕ → ExtendedInitial b}
    {ξ : Configuration} {ξN : ℕ → Configuration} {r : ℕ → ℝ}
    (happrox : ∀ N, (ξN N).Simple ∧ (ξN N).Cutoff b ∧ squareTail (ξN N) b < ⊤ ∧
      (u N).IsEmbedding (ξN N).mass (r N))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (_hSimple : ξ.Simple) (hInfinite : ξ.Infinite) (hsep : UniformSquareSeparation ξN) :
    v.gamma2 = 0 :=
  gamma2_eq_zero_of_uniformSquareSeparation (fun N => (happrox N).2.2.2) h hroot hInfinite hsep

end
end InfiniteDyson
