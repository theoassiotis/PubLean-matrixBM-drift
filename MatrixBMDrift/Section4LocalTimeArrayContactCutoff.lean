module
public import MatrixBMDrift.Section4LocalTimeArrayContactCharts

/-! Literal compact cutoff and pointwise majorization for a third contact. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The genuine continuous strip cutoff has support inside the requested strip. -/
def neighborStripCutoff (d : ℕ) (z : ℝ) : ℝ :=
  contactRamp (1-(d+1:ℝ)*|z|)
lemma continuous_neighborStripCutoff (d : ℕ) : Continuous (neighborStripCutoff d) :=
  continuous_contactRamp.comp (continuous_const.sub (continuous_const.mul continuous_abs))
lemma neighborStripCutoff_bounds (d : ℕ) (z : ℝ) :
    0 ≤ neighborStripCutoff d z ∧ neighborStripCutoff d z ≤ 1 :=
  contactRamp_bounds _
lemma neighborStripCutoff_zero (d : ℕ) : neighborStripCutoff d 0 = 1 := by
  simp [neighborStripCutoff,contactRamp]
lemma neighborStripCutoff_support (d : ℕ) {z : ℝ}
    (hz : neighborStripCutoff d z ≠ 0) : |z| ≤ 1/(d+1:ℝ) := by
  have hp := contactRamp_pos_argument hz
  apply (le_div_iff₀ (by positivity : (0:ℝ) < d+1)).mpr
  nlinarith

/-- The target is a literal third scalar particle, left in the remaining
coordinates of the curvature split. -/
def arrayContactTest {n : ℕ} (i j : Particle n) (_hij : i ≠ j)
    (k : {k : Particle n // ¬(k=i ∨ k=j)}) (m d : ℕ) (x : HalfArray n) : ℝ :=
  arrayContactCutoff m x * neighborStripCutoff d (x j.1 j.2-x k.val.1 k.val.2)

lemma continuous_arrayContactTest {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (k : {k : Particle n // ¬(k=i ∨ k=j)}) (m d : ℕ) :
    Continuous (arrayContactTest i j hij k m d) := by
  have hj : Continuous (fun x : HalfArray n => x j.1 j.2) :=
    (continuous_apply j.2).comp (continuous_apply j.1)
  have hk : Continuous (fun x : HalfArray n => x k.val.1 k.val.2) :=
    (continuous_apply k.val.2).comp (continuous_apply k.val.1)
  exact (continuous_arrayContactCutoff m).mul
    ((continuous_neighborStripCutoff d).comp (hj.sub hk))
lemma arrayContactTest_bounds {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (k : {k : Particle n // ¬(k=i ∨ k=j)}) (m d : ℕ) (x : HalfArray n) :
    0 ≤ arrayContactTest i j hij k m d x ∧ arrayContactTest i j hij k m d x ≤ 1 := by
  exact ⟨mul_nonneg (arrayContactCutoff_bounds _ _).1 (neighborStripCutoff_bounds _ _).1,
    (mul_le_mul (arrayContactCutoff_bounds _ _).2 (neighborStripCutoff_bounds _ _).2
      (neighborStripCutoff_bounds _ _).1 (by norm_num)).trans_eq (by norm_num)⟩

/-- This continuous encoded gap vanishes exactly on the contact inside the
plateau of a spatial cutoff, making the existing null bridge applicable. -/
def arrayLocalizedContactGap {n : ℕ} (j k : Particle n) (m : ℕ) (x : HalfArray n) : ℝ :=
  |x j.1 j.2-x k.1 k.2|+(1-arrayContactCutoff m x)
lemma continuous_arrayLocalizedContactGap {n : ℕ} (j k : Particle n) (m : ℕ) :
    Continuous (arrayLocalizedContactGap j k m) := by
  have hj : Continuous (fun x : HalfArray n => x j.1 j.2) :=
    (continuous_apply j.2).comp (continuous_apply j.1)
  have hk : Continuous (fun x : HalfArray n => x k.1 k.2) :=
    (continuous_apply k.2).comp (continuous_apply k.1)
  exact (hj.sub hk).abs.add (continuous_const.sub (continuous_arrayContactCutoff m))
lemma arrayLocalizedContactGap_eq_zero_iff {n : ℕ} (j k : Particle n) (m : ℕ) (x : HalfArray n) :
    arrayLocalizedContactGap j k m x = 0 ↔
      x j.1 j.2=x k.1 k.2 ∧ arrayContactCutoff m x=1 := by
  have hb := (arrayContactCutoff_bounds m x).2
  dsimp only [arrayLocalizedContactGap]
  constructor
  · intro h
    have ha : |x j.1 j.2-x k.1 k.2|=0 := by linarith [abs_nonneg (x j.1 j.2-x k.1 k.2)]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp ha), by linarith⟩
  · rintro ⟨he,hc⟩
    simp [he,hc]
lemma arrayContactTest_eq_one_on_localizedContact {n : ℕ} (i j : Particle n) (hij : i ≠ j)
    (k : {k : Particle n // ¬(k=i ∨ k=j)}) (m d : ℕ) (x : HalfArray n)
    (hx : arrayLocalizedContactGap j k.val m x=0) : arrayContactTest i j hij k m d x=1 := by
  obtain ⟨he,hc⟩ := (arrayLocalizedContactGap_eq_zero_iff j k.val m x).mp hx
  simp [arrayContactTest,hc,he,neighborStripCutoff_zero]

/-- Full literal pointwise domination, with a compact Borel spatial weight.
No support or domination hypothesis is left to the caller. -/
theorem arrayContactTest_curvature_domination {n : ℕ}
    (i j : Particle n) (hij : i ≠ j) (k : {k : Particle n // ¬(k=i ∨ k=j)})
    (m d : ℕ) (B Q ε : ℝ) (hB : 0 ≤ B) (x : HalfArray n) (hx : InHalfArray x)
    (hQ : x ∈ arrayContactChart m → (1/2:ℝ)*Q ≤ B) :
    ENNReal.ofReal ((1/2:ℝ)*softAbsoluteCurvature ε (x i.1 i.2-x j.1 j.2)*Q*
      arrayContactTest i j hij k m d x) ≤
    arrayNeighborCurvatureCost i j hij (fun r => r k)
      (-(m+1:ℝ)) (m+1:ℝ) (m+1:ℝ) ε (1/(d+1:ℝ)) (arrayContactWeight m B) x := by
  let l := arrayContactTest i j hij k m d x
  have hs (hl : l ≠ 0) : x ∈ arrayContactChart m :=
    arrayContactCutoff_support m hx (mul_ne_zero_iff.mp hl).1
  have hw : ENNReal.ofReal ((1/2:ℝ)*Q*l) ≤ arrayContactWeight m B x := by
    by_cases hl : l=0
    · simp [hl]
    · rw [arrayContactWeight, indicator_of_mem (hs hl)]
      apply ENNReal.ofReal_le_ofReal
      calc
        (1/2:ℝ)*Q*l ≤ B*l := mul_le_mul_of_nonneg_right (hQ (hs hl))
          (arrayContactTest_bounds i j hij k m d x).1
        _ ≤ B := by nlinarith [(arrayContactTest_bounds i j hij k m d x).2]
  have hsupport : l ≠ 0 →
      let p := twoCoordinateSplit i j hij
        ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x)
      p.2 ∈ univ.pi (fun _ => Icc (-(m+1:ℝ)) (m+1:ℝ)) ∧
        p.1.2 ∈ Icc (p.2 k-1/(d+1:ℝ)) (p.2 k+1/(d+1:ℝ)) ∧
        p.1.1 ∈ Icc (-(m+1:ℝ)) (m+1:ℝ) := by
    intro hl
    dsimp only
    simp only [twoCoordinateSplit_array_fst,twoCoordinateSplit_array_snd,
      twoCoordinateSplit_array_rest,mem_univ_pi]
    refine ⟨fun q => arrayContactChart_coordinate_bound m (hs hl) q.val, ?_,
      arrayContactChart_coordinate_bound m (hs hl) i⟩
    have ha := abs_le.mp (neighborStripCutoff_support d (mul_ne_zero_iff.mp hl).2)
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  simpa only [twoCoordinateSplit_array_fst,twoCoordinateSplit_array_snd] using
    arrayNeighborCurvatureCost_dominates_halfCurvature i j hij (fun r => r k)
      (-(m+1:ℝ)) (m+1:ℝ) (m+1:ℝ) ε (1/(d+1:ℝ)) (arrayContactWeight m B) x Q l hw hsupport

end MatrixBMDrift
