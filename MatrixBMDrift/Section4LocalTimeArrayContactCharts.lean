module
public import MatrixBMDrift.Section4LocalTimeArrayInductionNull
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! Explicit compact carrier charts for neighboring-contact localization. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The open part of the carrier consists of strictly positive ordered rows. -/
def arrayRowDomain (n : ℕ) : Set (HalfArray n) :=
  {x | ∀ k, x k ∈ positiveChamber (rowWidth k)}

/-- The weak wall inequalities are a closed condition, including at contact. -/
def arrayWallDomain (n : ℕ) : Set (HalfArray n) :=
  {x | ∀ j : Particle n,
    (∀ v ∈ lowerNeighbor j, arrayAt x v.1 v.2 ≤ x j.1 j.2) ∧
    ∀ v ∈ upperNeighbor j, x j.1 j.2 ≤ arrayAt x v.1 v.2}

lemma isOpen_arrayRowDomain (n : ℕ) : IsOpen (arrayRowDomain n) := by
  simp only [arrayRowDomain, ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_orderedIn isOpen_Ioi).preimage (continuous_apply k)

lemma isClosed_arrayWallDomain (n : ℕ) : IsClosed (arrayWallDomain n) := by
  simp only [arrayWallDomain, ofPred_forall, ofPred_and]
  apply isClosed_iInter
  intro j
  apply IsClosed.inter
  · exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le (continuous_arrayAt v.1 v.2)
        ((continuous_apply j.2).comp (continuous_apply j.1))
  · exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply j.2).comp (continuous_apply j.1))
        (continuous_arrayAt v.1 v.2)

lemma arrayRowDomain_compl_nonempty {n : ℕ} (hn : 0 < n) :
    (arrayRowDomain n)ᶜ.Nonempty := by
  refine ⟨0, ?_⟩
  intro h
  have hp := (h (topLevel hn)).1 ⟨0, by simpa [rowWidth_top hn] using hn⟩
  exact (lt_irrefl (0 : ℝ)) hp

/-- Distance to the bad row set is a continuous, strictly positive gauge
on the genuine carrier. Weak contacts are retained. -/
def arrayCarrierGauge {n : ℕ} (x : HalfArray n) : ℝ :=
  Metric.infDist x (arrayRowDomain n)ᶜ

lemma continuous_arrayCarrierGauge (n : ℕ) : Continuous (@arrayCarrierGauge n) :=
  Metric.continuous_infDist_pt _

lemma arrayCarrierGauge_pos {n : ℕ} (hn : 0 < n) {x : HalfArray n}
    (hx : InHalfArray x) : 0 < arrayCarrierGauge x :=
  ((isOpen_arrayRowDomain n).isClosed_compl.notMem_iff_infDist_pos
    (arrayRowDomain_compl_nonempty hn)).mp (fun h => h hx.1)

 
def arrayContactChart {n : ℕ} (m : ℕ) : Set (HalfArray n) :=
  Metric.closedBall 0 (m+1:ℝ) ∩
    {x | 1/(m+1:ℝ) ≤ arrayCarrierGauge x} ∩ arrayWallDomain n

lemma isCompact_arrayContactChart {n : ℕ} (m : ℕ) :
    IsCompact (@arrayContactChart n m) := by
  apply (isCompact_closedBall (0 : HalfArray n) (m+1:ℝ)).of_isClosed_subset
  · exact ((Metric.isClosed_closedBall.inter
      (isClosed_le continuous_const (continuous_arrayCarrierGauge n))).inter
      (isClosed_arrayWallDomain n))
  · exact fun _ hx => hx.1.1

lemma arrayContactChart_carrier {n : ℕ} (m : ℕ) {x : HalfArray n}
    (hx : x ∈ arrayContactChart m) : InHalfArray x := by
  refine ⟨?_, hx.2⟩
  by_contra h
  have hz : arrayCarrierGauge x = 0 := Metric.infDist_zero_of_mem h
  have hp : (0:ℝ) < 1/(m+1:ℝ) := by positivity
  exact (not_le_of_gt hp) (hz ▸ hx.1.2)

/-- A continuous ramp equal to one above one, and zero below zero. -/
def contactRamp (z : ℝ) : ℝ := min 1 (max 0 z)
lemma continuous_contactRamp : Continuous contactRamp :=
  continuous_const.min (continuous_const.max continuous_id)
lemma contactRamp_bounds (z : ℝ) : 0 ≤ contactRamp z ∧ contactRamp z ≤ 1 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
lemma contactRamp_eq_one {z : ℝ} (hz : 1 ≤ z) : contactRamp z = 1 := by
  simp [contactRamp, max_eq_right (by linarith : 0 ≤ z), min_eq_left hz]
lemma contactRamp_pos_argument {z : ℝ} (hz : contactRamp z ≠ 0) : 0 < z := by
  by_contra h
  exact hz (by simp [contactRamp, max_eq_left (le_of_not_gt h)])

/-- A globally continuous compact localization on carrier paths. The wall
condition is imposed in the compact chart, rather than in this continuous function. -/
def arrayContactCutoff {n : ℕ} (m : ℕ) (x : HalfArray n) : ℝ :=
  contactRamp ((m+1:ℝ)-dist x 0) *
    contactRamp ((m+1:ℝ)*arrayCarrierGauge x-1)

lemma continuous_arrayContactCutoff {n : ℕ} (m : ℕ) :
    Continuous (@arrayContactCutoff n m) :=
  (continuous_contactRamp.comp (continuous_const.sub (continuous_id.dist continuous_const))).mul
    (continuous_contactRamp.comp ((continuous_const.mul (continuous_arrayCarrierGauge n)).sub continuous_const))

lemma arrayContactCutoff_bounds {n : ℕ} (m : ℕ) (x : HalfArray n) :
    0 ≤ arrayContactCutoff m x ∧ arrayContactCutoff m x ≤ 1 := by
  exact ⟨mul_nonneg (contactRamp_bounds _).1 (contactRamp_bounds _).1,
    (mul_le_mul (contactRamp_bounds _).2 (contactRamp_bounds _).2
      (contactRamp_bounds _).1 (by norm_num)).trans_eq (by norm_num)⟩

lemma arrayContactCutoff_support {n : ℕ} (m : ℕ) {x : HalfArray n}
    (hx : InHalfArray x) (hc : arrayContactCutoff m x ≠ 0) :
    x ∈ arrayContactChart m := by
  have ha := contactRamp_pos_argument (mul_ne_zero_iff.mp hc).1
  have hb := contactRamp_pos_argument (mul_ne_zero_iff.mp hc).2
  refine ⟨⟨?_, ?_⟩, hx.2⟩
  · exact Metric.mem_closedBall.mpr (by linarith)
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < m+1)).mpr
    nlinarith

/-- Every carrier point eventually belongs to the plateau of the explicit cutoffs. -/
lemma exists_arrayContactCutoff_eq_one {n : ℕ} (hn : 0 < n) {x : HalfArray n}
    (hx : InHalfArray x) : ∃ m : ℕ, arrayContactCutoff m x = 1 := by
  have hg := arrayCarrierGauge_pos hn hx
  obtain ⟨m, hm⟩ := exists_nat_gt (max (dist x 0) (2 / arrayCarrierGauge x))
  have hd : dist x 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  have he : 2 / arrayCarrierGauge x < (m:ℝ) := (le_max_right _ _).trans_lt hm
  have hmul : 2 < (m:ℝ)*arrayCarrierGauge x := (div_lt_iff₀ hg).mp he
  refine ⟨m, ?_⟩
  dsimp only [arrayContactCutoff]
  rw [contactRamp_eq_one (by linarith), contactRamp_eq_one (by nlinarith)]
  norm_num

/-- The selected scalar chart labels reduce to the literal array coordinates. -/
lemma twoCoordinateSplit_array_fst {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (x : HalfArray n) :
    (twoCoordinateSplit i j hij
      ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)).1.1 =
      x i.1 i.2 := by
  rfl
lemma twoCoordinateSplit_array_snd {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (x : HalfArray n) :
    (twoCoordinateSplit i j hij
      ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)).1.2 =
      x j.1 j.2 := by
  rfl
lemma twoCoordinateSplit_array_rest {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (x : HalfArray n) (k : {k : Particle n // ¬(k=i ∨ k=j)}) :
    (twoCoordinateSplit i j hij
      ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)).2 k =
      x k.val.1 k.val.2 := by
  rfl

/-- A box bound in the actual finite dependent-product norm. -/
lemma arrayContactChart_coordinate_bound {n : ℕ} (m : ℕ) {x : HalfArray n}
    (hx : x ∈ arrayContactChart m) (i : Particle n) :
    x i.1 i.2 ∈ Icc (-(m+1:ℝ)) (m+1:ℝ) := by
  have hnorm : ‖x‖ ≤ (m+1:ℝ) := by simpa [dist_eq_norm] using hx.1.1
  have hcoord : ‖x i.1 i.2‖ ≤ ‖x‖ :=
    (norm_le_pi_norm (x i.1) i.2).trans (norm_le_pi_norm x i.1)
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hcoord.trans hnorm)

/-- The discontinuous spatial weight is Borel and bounded; the continuous
cutoff is kept separate for passage to the Stieltjes limit. -/
def arrayContactWeight {n : ℕ} (m : ℕ) (B : ℝ) : HalfArray n → ℝ≥0∞ :=
  (arrayContactChart m).indicator (fun _ => ENNReal.ofReal B)

lemma measurable_arrayContactWeight {n : ℕ} (m : ℕ) (B : ℝ) :
    Measurable (@arrayContactWeight n m B) :=
  measurable_const.indicator (isCompact_arrayContactChart m).measurableSet
lemma arrayContactWeight_le {n : ℕ} (m : ℕ) (B : ℝ) (x : HalfArray n) :
    arrayContactWeight m B x ≤ ENNReal.ofReal B := by
  classical
  by_cases hx : x ∈ arrayContactChart m <;> simp [arrayContactWeight, hx]
lemma arrayContactWeight_eq_zero {n : ℕ} (m : ℕ) (B : ℝ) {x : HalfArray n}
    (hx : x ∉ arrayContactChart m) : arrayContactWeight m B x = 0 :=
  indicator_of_notMem hx _

/-- The bracket coefficient is bounded on each actual compact carrier chart;
continuity is needed only on the physical interval. -/
lemma exists_arrayContactChart_bracket_bound {n : ℕ} (m : ℕ)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Ioi 0)) (i j : Particle n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ arrayContactChart m,
      (1/2:ℝ)*(2*a (x i.1 i.2)+2*a (x j.1 j.2)) ≤ B := by
  have hc (k : Particle n) : ContinuousOn (fun x : HalfArray n => a (x k.1 k.2))
      (arrayContactChart m) := by
    apply ha.comp (((continuous_apply k.2).comp (continuous_apply k.1)).continuousOn)
    intro x hx
    exact (arrayContactChart_carrier m hx).1 k.1 |>.1 k.2
  have hQ : ContinuousOn (fun x : HalfArray n =>
      (1/2:ℝ)*(2*a (x i.1 i.2)+2*a (x j.1 j.2))) (arrayContactChart m) :=
    continuousOn_const.mul ((continuousOn_const.mul (hc i)).add (continuousOn_const.mul (hc j)))
  obtain ⟨B,hB⟩ := (isCompact_arrayContactChart m).exists_bound_of_continuousOn hQ
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))⟩

end MatrixBMDrift
