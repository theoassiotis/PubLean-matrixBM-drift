module

public import MatrixBMDrift.GeneralSpatialSpectralTerminal
public import MatrixBMDrift.GeneralSpatialPairThreshold

/-! Finite algebra of the actual threshold recursion, separated from the
one-pair entrance analysis. The entrance ratios need not be normalized to one. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace MatrixBMDrift.AppendixB

/-- Scalar receiving facts for two consecutive positive physical transfers. -/
structure GeneralSpatialPairRatioLaws (w : ℕ → ℝ → ℝ) (rate : ℕ → ℝ)
    (R : ℕ → ℕ → ℝ → ℝ) (L : ℕ → ℕ → ℝ) (j : ℕ) : Prop where
  self : ∀ k ≤ j, ∀ y > 0, R k k y = 1
  strict : ∀ p k, p < k → k ≤ j → rate p < rate k
  even_integrable : ∀ k < j, ∀ p ≤ k, ∀ y > 0,
    IntegrableOn (fun x => R p k x * w (2*k) x) (Ioo (0:ℝ) y)
  odd_integrable : ∀ k < j, ∀ p ≤ k, ∀ y > 0,
    IntegrableOn (fun x => positiveThresholdForward (R p k) (w (2*k)) x * w (2*k+1) x)
      (Ioo (0:ℝ) y)
  pair : ∀ k < j, ∀ p ≤ k, ∀ y > 0,
    -positiveThresholdForward (positiveThresholdForward (R p k) (w (2*k))) (w (2*k+1)) y =
      (R p (k+1) y-L p (k+1))/(rate (k+1)-rate p)

theorem generalSpatialForward_finset_ratios {ι : Type*} (s : Finset ι)
    {w : ℕ → ℝ → ℝ} {rate : ℕ → ℝ} {R : ℕ → ℕ → ℝ → ℝ} {L : ℕ → ℕ → ℝ} {j : ℕ}
    (H : GeneralSpatialPairRatioLaws w rate R L j) {k : ℕ} (hk : k < j)
    (p : ι → ℕ) (c : ι → ℝ) (hp : ∀ i ∈ s, p i ≤ k)
    (f : ℝ → ℝ) (hf : ∀ x > 0, f x = ∑ i ∈ s, c i * R (p i) k x)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => f x*w (2*k) x) (Ioo (0:ℝ) y) ∧
    IntegrableOn (fun x => positiveThresholdForward f (w (2*k)) x*w (2*k+1) x) (Ioo (0:ℝ) y) ∧
    -positiveThresholdForward (positiveThresholdForward f (w (2*k))) (w (2*k+1)) y =
      ∑ i ∈ s, c i/(rate (k+1)-rate (p i)) * (R (p i) (k+1) y-L (p i) (k+1)) := by
  let E (i : ι) := positiveThresholdForward (R (p i) k) (w (2*k))
  have hEven (v : ℝ) (hv : 0 < v) :
      IntegrableOn (fun x => f x*w (2*k) x) (Ioo (0:ℝ) v) := by
    apply (integrable_finsetSum s (fun i hi => (H.even_integrable k hk (p i) (hp i hi) v hv).const_mul (c i))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [hf x hx.1,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
  have hE (v : ℝ) (hv : 0 < v) :
      positiveThresholdForward f (w (2*k)) v = ∑ i ∈ s, c i*E i v := by
    change (∫ x in Ioo (0:ℝ) v, f x*w (2*k) x) = _
    calc
      _ = ∫ x in Ioo (0:ℝ) v, ∑ i ∈ s, c i*(R (p i) k x*w (2*k) x) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        dsimp only
        rw [hf x hx.1,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
      _ = _ := by
        rw [integral_finsetSum _ (fun i hi => (H.even_integrable k hk (p i) (hp i hi) v hv).const_mul (c i))]
        simp_rw [integral_const_mul]
        rfl
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) y) :
      positiveThresholdForward f (w (2*k)) x*w (2*k+1) x =
        ∑ i ∈ s, c i*(E i x*w (2*k+1) x) := by
    rw [hE x hx.1,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  have hi (i : ι) (his : i ∈ s) : IntegrableOn
      (fun x => c i*(E i x*w (2*k+1) x)) (Ioo (0:ℝ) y) :=
    (H.odd_integrable k hk (p i) (hp i his) y hy).const_mul _
  refine ⟨hEven y hy,?_,?_⟩
  · apply (integrable_finsetSum s hi).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (he x hx).symm
  · change -(∫ x in Ioo (0:ℝ) y, positiveThresholdForward f (w (2*k)) x*w (2*k+1) x) = _
    rw [setIntegral_congr_fun measurableSet_Ioo he,integral_finsetSum _ hi,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i his
    rw [integral_const_mul]
    have h := H.pair k hk (p i) (hp i his) y hy
    change -(c i*(∫ x in Ioo (0:ℝ) y, E i x*w (2*k+1) x)) = _
    rw [neg_mul_eq_mul_neg,show -(∫ x in Ioo (0:ℝ) y, E i x*w (2*k+1) x) = _ from h]
    ring

/-- Signed physical birth recursion, at the successive primal levels. -/
def generalSpatialSignedOddForward (w : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,i,_ => if i=0 then 1 else 0
  | k+1,i,y => if i=k+1 then 1 else if i≤k then
      -positiveThresholdForward (positiveThresholdForward (generalSpatialSignedOddForward w k i)
        (w (2*k))) (w (2*k+1)) y else 0

/-- The actual finite signed columns have a triangular ratio basis. -/
theorem exists_generalSpatialSignedOddForward_basis
    {w : ℕ → ℝ → ℝ} {rate : ℕ → ℝ} {R : ℕ → ℕ → ℝ → ℝ} {L : ℕ → ℕ → ℝ} {j : ℕ}
    (H : GeneralSpatialPairRatioLaws w rate R L j) :
    ∃ C : Matrix (Fin (j+1)) (Fin (j+1)) ℝ,
      C.IsUpperTriangular ∧ (∀ i, 0 < C i i) ∧
      ∀ (i : Fin (j+1)) y, 0 < y → generalSpatialSignedOddForward w j i.val y =
        ∑ p : Fin (j+1), C i p * R p.val j y := by
  induction j with
  | zero =>
    refine ⟨fun _ _ => 1,?_,(fun _ => zero_lt_one),?_⟩
    · intro i k hik
      change k.val < i.val at hik
      omega
    · intro i y hy
      simp [generalSpatialSignedOddForward,H.self 0 le_rfl y hy]
  | succ j ih =>
    have Hprev : GeneralSpatialPairRatioLaws w rate R L j :=
      ⟨fun k hk => H.self k (by omega),fun p k hpk hk => H.strict p k hpk (by omega),
       fun k hk => H.even_integrable k (by omega),fun k hk => H.odd_integrable k (by omega),
       fun k hk => H.pair k (by omega)⟩
    obtain ⟨C,hTri,hDiag,hC⟩ := ih Hprev
    let A (i p : Fin (j+1)) := C i p/(rate (j+1)-rate p.val)
    let D : Matrix (Fin (j+2)) (Fin (j+2)) ℝ := fun i p =>
      Fin.lastCases (Fin.lastCases 1 (fun _ => 0) p)
        (fun i₀ => Fin.lastCases (-∑ q, A i₀ q*L q.val (j+1)) (A i₀) p) i
    refine ⟨D,?_,?_,?_⟩
    · intro i k hki
      induction i using Fin.lastCases with
      | last =>
        induction k using Fin.lastCases with
        | last => exact (lt_irrefl _ hki).elim
        | cast k => simp [D]
      | cast i =>
        induction k using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hki).elim
        | cast k =>
          have hz := hTri (Fin.castSucc_lt_castSucc_iff.mp hki)
          simp [D,A,hz]
    · intro i
      induction i using Fin.lastCases with
      | last => simp [D]
      | cast i =>
        simpa only [D,Fin.lastCases_castSucc,A] using
          div_pos (hDiag i) (sub_pos.mpr (H.strict i.val (j+1) (by omega) le_rfl))
    · intro i y hy
      rw [Fin.sum_univ_castSucc]
      induction i using Fin.lastCases with
      | last => simp [D,generalSpatialSignedOddForward,Fin.val_last,H.self (j+1) le_rfl y hy]
      | cast i =>
        have hi : i.val≤j := by omega
        have hi' : i.val≠j+1 := by omega
        have h := (generalSpatialForward_finset_ratios Finset.univ H (by omega : j<j+1)
          (fun p : Fin (j+1) => p.val) (C i) (fun p _ => by omega) _ (hC i) hy).2.2
        simp only [generalSpatialSignedOddForward,Fin.val_castSucc,hi',ite_false,hi,ite_true,
          D,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_last,H.self (j+1) le_rfl y hy,mul_one]
        change _ = (∑ p, A i p*R p.val (j+1) y)-∑ p, A i p*L p.val (j+1)
        rw [h]
        simp only [A,mul_sub,Finset.sum_sub_distrib]

/-- Restrict a checked scalar receiver to an earlier finite stage. -/
theorem GeneralSpatialPairRatioLaws.truncate
    {w : ℕ → ℝ → ℝ} {rate : ℕ → ℝ} {R : ℕ → ℕ → ℝ → ℝ} {L : ℕ → ℕ → ℝ} {j : ℕ}
    (H : GeneralSpatialPairRatioLaws w rate R L j) {k : ℕ} (hk : k ≤ j) :
    GeneralSpatialPairRatioLaws w rate R L k :=
  ⟨fun p hp => H.self p (by omega),fun p q hpq hq => H.strict p q hpq (by omega),
   fun p hp => H.even_integrable p (by omega),fun p hp => H.odd_integrable p (by omega),
   fun p hp => H.pair p (by omega)⟩

private theorem positiveThresholdForward_congr_pos (w f g : ℝ → ℝ)
    (h : ∀ x > 0, f x=g x) (y : ℝ) :
    positiveThresholdForward f w y=positiveThresholdForward g w y := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [h x hx.1]

private theorem positiveThresholdForward_const (w f : ℝ → ℝ) (c y : ℝ) :
    positiveThresholdForward (fun x => c*f x) w y=c*positiveThresholdForward f w y := by
  change (∫ x in Ioo (0:ℝ) y, c*f x*w x) = c*(∫ x in Ioo (0:ℝ) y, f x*w x)
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

/-- The signed recursion is the literal positive physical carry with the
single sign attached to its number of unequal links. -/
theorem generalSpatialSignedOddForward_eq_carry (w : ℕ → ℝ → ℝ)
    (k i : ℕ) (hi : i ≤ k) {y : ℝ} (hy : 0 < y) :
    generalSpatialSignedOddForward w k i y =
      (-1:ℝ)^(k-i)*generalSpatialCarryFrom w (2*i) (2*k-2*i) y := by
  induction k generalizing y with
  | zero =>
    have hi0 : i=0 := by omega
    subst i
    simp [generalSpatialSignedOddForward,generalSpatialCarryFrom,
      spatialPropagation_positiveExtension,hy]
  | succ k ih =>
    by_cases hib : i=k+1
    · subst i
      simp [generalSpatialSignedOddForward,generalSpatialCarryFrom,
        spatialPropagation_positiveExtension,hy]
    · have hik : i≤k := by omega
      have hsign : k+1-i=(k-i)+1 := by omega
      have hsteps : 2*(k+1)-2*i=(2*k-2*i)+1+1 := by omega
      have hweight : 2*i+(2*k-2*i)=2*k := by omega
      have hweight' : 2*i+(2*k-2*i+1)=2*k+1 := by omega
      simp only [generalSpatialSignedOddForward,hib,ite_false,hik,ite_true]
      have hforward : positiveThresholdForward (generalSpatialSignedOddForward w k i) (w (2*k)) =
          fun x => (-1:ℝ)^(k-i)*positiveThresholdForward
            (generalSpatialCarryFrom w (2*i) (2*k-2*i)) (w (2*k)) x := by
        funext x
        rw [positiveThresholdForward_congr_pos _ _ _ (fun z hz => ih hik hz)]
        exact positiveThresholdForward_const _ _ _ _
      rw [hforward,positiveThresholdForward_const,hsteps,generalSpatialCarryFrom,generalSpatialCarryFrom,
        hweight,hweight',hsign,pow_succ]
      ring

/-- Actual local products at both halves of every pair, before passage to
an arbitrary terminal function. -/
theorem generalSpatialSignedOddForward_localProducts
    {w : ℕ → ℝ → ℝ} {rate : ℕ → ℝ} {R : ℕ → ℕ → ℝ → ℝ} {L : ℕ → ℕ → ℝ} {j : ℕ}
    (H : GeneralSpatialPairRatioLaws w rate R L j) {k i : ℕ} (hk : k < j) (hi : i ≤ k)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => generalSpatialSignedOddForward w k i x*w (2*k) x) (Ioo (0:ℝ) y) ∧
    IntegrableOn (fun x => positiveThresholdForward (generalSpatialSignedOddForward w k i)
      (w (2*k)) x*w (2*k+1) x) (Ioo (0:ℝ) y) := by
  obtain ⟨C,_hTri,_hDiag,hC⟩ := exists_generalSpatialSignedOddForward_basis (H.truncate hk.le)
  exact (generalSpatialForward_finset_ratios Finset.univ H hk
    (fun p : Fin (k+1) => p.val) (C ⟨i,by omega⟩) (fun p _ => by omega)
    _ (hC ⟨i,by omega⟩) hy).imp_right (fun h => h.1)

/-- Each scalar pair supplies both local products of every literal physical carry. -/
theorem generalSpatialCarryFrom_pair_localProducts
    {w : ℕ → ℝ → ℝ} {rate : ℕ → ℝ} {R : ℕ → ℕ → ℝ → ℝ} {L : ℕ → ℕ → ℝ} {j : ℕ}
    (H : GeneralSpatialPairRatioLaws w rate R L j) {k i : ℕ} (hk : k < j) (hi : i ≤ k)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => generalSpatialCarryFrom w (2*i) (2*k-2*i) x*w (2*k) x) (Ioo (0:ℝ) y) ∧
    IntegrableOn (fun x => generalSpatialCarryFrom w (2*i) (2*k-2*i+1) x*w (2*k+1) x) (Ioo (0:ℝ) y) := by
  obtain ⟨hE,hO⟩ := generalSpatialSignedOddForward_localProducts H hk hi hy
  let c : ℝ := (-1)^(k-i)
  have hc : IsUnit c := isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hEven : Integrable (fun x => c*(generalSpatialCarryFrom w (2*i) (2*k-2*i) x*w (2*k) x))
      (volume.restrict (Ioo (0:ℝ) y)) := by
    apply hE.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [generalSpatialSignedOddForward_eq_carry w k i hi hx.1]
    exact mul_assoc _ _ _
  have hforward : positiveThresholdForward (generalSpatialSignedOddForward w k i) (w (2*k)) =
      fun x => c*generalSpatialCarryFrom w (2*i) (2*k-2*i+1) x := by
    funext x
    rw [positiveThresholdForward_congr_pos _ _ _
      (fun z hz => generalSpatialSignedOddForward_eq_carry w k i hi hz),positiveThresholdForward_const]
    dsimp only [c]
    congr 1
    rw [generalSpatialCarryFrom,show 2*i+(2*k-2*i)=2*k by omega]
  have hOdd : Integrable (fun x => c*(generalSpatialCarryFrom w (2*i) (2*k-2*i+1) x*w (2*k+1) x))
      (volume.restrict (Ioo (0:ℝ) y)) := by
    apply hO.congr
    filter_upwards with x
    rw [hforward]
    exact mul_assoc _ _ _
  exact ⟨(integrable_const_mul_iff hc _).mp hEven,(integrable_const_mul_iff hc _).mp hOdd⟩

/-- The finite scalar receiver discharges every local product in the full
physical array, including both parity classes of an arbitrary birth path. -/
theorem generalSpatialLocalProducts_of_pairRatioLaws
    {w : ℕ → ℝ → ℝ} {rate : ℕ → ℝ} {R : ℕ → ℕ → ℝ → ℝ} {L : ℕ → ℕ → ℝ} {j : ℕ}
    (H : GeneralSpatialPairRatioLaws w rate R L j) : GeneralSpatialLocalProducts w j := by
  intro i q hq y hy
  let k := i.val+q/2
  have hik : i.val≤k := by dsimp [k]; omega
  have hkj : k<j := by dsimp [k]; omega
  have h := generalSpatialCarryFrom_pair_localProducts H hkj hik hy
  rcases Nat.mod_two_eq_zero_or_one q with he | ho
  · have hsteps : q=2*k-2*i.val := by dsimp [k]; omega
    have hw : 2*i.val+q=2*k := by omega
    rw [hw,hsteps]
    exact h.1
  · have hsteps : q=2*k-2*i.val+1 := by dsimp [k]; omega
    have hw : 2*i.val+q=2*k+1 := by omega
    rw [hw,hsteps]
    exact h.2

/-- Terminal triangular basis of the actual physical carries, with the
literal path sign. This is the finite algebra consumed by spectral terminals. -/
theorem exists_generalSpatialCarry_basis
    {w : ℕ → ℝ → ℝ} {rate : ℕ → ℝ} {R : ℕ → ℕ → ℝ → ℝ} {L : ℕ → ℕ → ℝ} {j : ℕ}
    (H : GeneralSpatialPairRatioLaws w rate R L j) :
    ∃ C : Matrix (Fin (j+1)) (Fin (j+1)) ℝ,
      C.IsUpperTriangular ∧ (∀ i, 0 < C i i) ∧
      ∀ (i : Fin (j+1)) y, 0 < y →
        (-1:ℝ)^(j-i.val)*generalSpatialCarry w i (2*j) y =
          ∑ p : Fin (j+1), C i p*R p.val j y := by
  obtain ⟨C,hTri,hDiag,hC⟩ := exists_generalSpatialSignedOddForward_basis H
  refine ⟨C,hTri,hDiag,?_⟩
  intro i y hy
  change (-1:ℝ)^(j-i.val)*generalSpatialCarryFrom w (2*i.val) (2*j-2*i.val) y = _
  rw [← generalSpatialSignedOddForward_eq_carry w j i.val (by omega) hy]
  exact hC i y hy

namespace GeneralSpatialDiffusionData
variable {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
include H

private theorem parameter_strict {p k : ℕ} (hpk : p < k) (hk : k ≤ j) :
    gibbsParameter rate p < gibbsParameter rate k := by
  have hp' : p<j+1 := by omega
  have hk' : k<j+1 := by omega
  simpa only [gibbsParameter,dif_pos hp',dif_pos hk'] using H.strict (show (⟨p,hp'⟩ : Fin (j+1)) < ⟨k,hk'⟩ from hpk)

/-- The checked entrance analysis supplies the literal scalar receiver for
all pairs of the finite array, with no additional analytic hypotheses. -/
theorem pairRatioLaws_exists :
    ∃ L : ℕ → ℕ → ℝ,
      GeneralSpatialPairRatioLaws (generalSpatialWeights D rate) (gibbsParameter rate)
        (fun p k y => D.eigenfunction (gibbsParameter rate p) y / D.eigenfunction (gibbsParameter rate k) y) L j := by
  let w := generalSpatialWeights D rate
  let R := fun p k y => D.eigenfunction (gibbsParameter rate p) y / D.eigenfunction (gibbsParameter rate k) y
  have hpairs (p k : ℕ) : ∃ c : ℝ, ∀ (_hp : p≤k) (_hk : k<j) (y : ℝ), 0<y →
      IntegrableOn (fun x => R p k x*w (2*k) x) (Ioo (0:ℝ) y) ∧
      IntegrableOn (fun x => positiveThresholdForward (R p k) (w (2*k)) x*w (2*k+1) x) (Ioo (0:ℝ) y) ∧
      -positiveThresholdForward (positiveThresholdForward (R p k) (w (2*k))) (w (2*k+1)) y =
        (R p (k+1) y-c)/(gibbsParameter rate (k+1)-gibbsParameter rate p) := by
    by_cases hp : p≤k ∧ k<j
    · obtain ⟨c,_hc,_hlim,hc⟩ := H.smooth.entrance_eigenfunctionRatio_pairThreshold H.interval H.entrance
        (gibbsParameter rate p) (gibbsParameter rate k) (gibbsParameter rate (k+1))
        (H.parameter_nonnegative p) (H.parameter_strict (by omega) (by omega))
        (H.parameter_admissible p) (H.parameter_admissible k) (H.parameter_admissible (k+1))
      refine ⟨c,fun _ _ y hy => ?_⟩
      obtain ⟨hE,hO,hPair⟩ := hc y hy
      let e := generalSpatialEqualWeight D rate k
      let s := generalSpatialScaleWeight D rate k
      let J := positiveThresholdForward (R p k) e
      have he (x : ℝ) (hx : 0<x) : w (2*k) x=e x := generalSpatialWeights_even D rate k hx
      have hs (x : ℝ) (hx : 0<x) : w (2*k+1) x=s x := generalSpatialWeights_odd D rate k hx
      have hJ (x : ℝ) : positiveThresholdForward (R p k) (w (2*k)) x=J x := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro z hz
        dsimp only
        rw [he z hz.1]
      have hEO : IntegrableOn (fun x => R p k x*w (2*k) x) (Ioo (0:ℝ) y) := by
        apply hE.congr
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [he x hx.1]
        rfl
      have hOO : IntegrableOn (fun x => positiveThresholdForward (R p k) (w (2*k)) x*w (2*k+1) x) (Ioo (0:ℝ) y) := by
        apply hO.congr
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [hJ x,hs x hx.1]
        rfl
      refine ⟨hEO,hOO,?_⟩
      have hIntegral : positiveThresholdForward (positiveThresholdForward (R p k) (w (2*k))) (w (2*k+1)) y =
          (c-R p (k+1) y)/(gibbsParameter rate (k+1)-gibbsParameter rate p) := by
        calc
          _ = ∫ x in Ioo (0:ℝ) y, J x*s x := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro x hx
            dsimp only
            rw [hJ x,hs x hx.1]
          _ = _ := hPair
      rw [hIntegral]
      ring
    · exact ⟨0,fun hpk hkj => (hp ⟨hpk,hkj⟩).elim⟩
  choose c hc using hpairs
  refine ⟨fun p k => c p (k-1),?_⟩
  refine ⟨?_,fun p k hpk hk => H.parameter_strict hpk hk,?_,?_,?_⟩
  · intro k hk y hy
    exact div_self (H.eigenfunction_positive (H.parameter_admissible k) hy).ne'
  · intro k hk p hp y hy
    exact (hc p k hp hk y hy).1
  · intro k hk p hp y hy
    exact (hc p k hp hk y hy).2.1
  · intro k hk p hp y hy
    simpa only [Nat.add_sub_cancel] using (hc p k hp hk y hy).2.2

/-- Every local forward product follows from the ordinary Section-4 data. -/
theorem localProducts : GeneralSpatialLocalProducts (generalSpatialWeights D rate) j := by
  obtain ⟨L,hL⟩ := H.pairRatioLaws_exists
  exact generalSpatialLocalProducts_of_pairRatioLaws hL

/-- The actual terminal ratio certificate, including positive triangular
diagonal, follows from the entrance analysis and the finite recursion. -/
theorem terminalRatioBasis_exists :
    ∃ C : Matrix (Fin (j+1)) (Fin (j+1)) ℝ,
      C.IsUpperTriangular ∧ (∀ i, 0<C i i) ∧ GeneralSpatialTerminalRatioBasis D rate C := by
  obtain ⟨L,hL⟩ := H.pairRatioLaws_exists
  obtain ⟨C,hTri,hDiag,hC⟩ := exists_generalSpatialCarry_basis hL
  refine ⟨C,hTri,hDiag,?_⟩
  intro i y hy
  simpa only [gibbsParameter,dite_eq_left (show j<j+1 by omega),dite_eq_left (Fin.isLt _),
    Fin.eta,Fin.last] using hC i y hy

end GeneralSpatialDiffusionData
end MatrixBMDrift.AppendixB
