module

public import InfiniteDyson.TsaiDensityPropagationWindow
public import InfiniteDyson.TsaiDensityPropagationReflection






@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The uniform positive-label part of (6.28) along the actual infinite
gap solution, with the entire endpoint fringe retained. -/
theorem LowerDensityGapSolution.ae_tsai_positive_density_displacement
    {F : Filtration Time m} {B Y : Particles Ω} {β κ ρ p : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β (ρ/2) x) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hx : RegularGaps κ ρ p (realGaps x))
    (hlower : ∀ᵐ ω ∂P, UniformTsaiBlockLowerDensity κ (ρ/2) (fun t i => Y i t ω))
    (T : Time) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≤ T, ∀ M : ℤ, 0 < M →
      |∑ i ∈ Finset.Ico 0 M, (Y i t ω-realGaps x i)| ≤ A*(1+|(M : ℝ)|^(1-κ)) := by
  obtain ⟨n, hn, Q, hcontrols⟩ :=
    hY.exists_tsai_density_block_controls hB hβ hκ hκ1 hρ hx hlower T hT
  let ρ' := 2*ρ/3
  have hρ' : 0 < ρ' := by dsimp [ρ']; positivity
  have hβ0 : 0 ≤ β := by linarith
  filter_upwards [hcontrols, hY.2, hY.ae_tsai_core_window_bound hB hβ0 hκ hκ1 hρ' hT hn Q]
    with ω hcontrol hy hwindow
  obtain ⟨k, hcommon, ⟨C, hC, hinit, hmass⟩, hinc, hnonneg⟩ := hcontrol
  obtain ⟨D, hD, hsize⟩ := exists_tsai_error_geometry_constant κ hκ hκ1 k
  let Cb := 2*Real.sqrt (T : ℝ)
  let c := tsaiAnchorDensity κ ρ'
  let CW := tsaiCoreWindowConstant β T c 0 (ρ'/4) C Cb D (1-κ)
  have hc : 0 < c := by dsimp [c, tsaiAnchorDensity]; positivity
  have hCW : 0 ≤ CW := tsaiCoreWindowConstant_nonneg hβ0 hc le_rfl (by positivity)
    hC (by dsimp [Cb]; positivity) hD.le (by linarith) T
  let m := tsaiBlockBoundary (1/κ) (k+2)
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ (by omega)
  have hm0 : m 0 = 0 := tsaiBlockBoundary_zero hθ (k+2)
  refine ⟨(n : ℝ)*CW + 2*C*D, by positivity, ?_⟩
  intro t ht M hM
  let L := m (-1)
  obtain ⟨g⟩ := exists_bufferedCoreGeometry hm hm0 (L := L) (U := M) (M := M)
    le_rfl hM.le le_rfl
  obtain ⟨_, hcover, hneighbor⟩ := hsize L M M g
  let W := 1+|(M : ℝ)|^(1-κ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let core := bufferedBlockCore m L M M
  let fringe := bufferedBlockFringe m L M M
  have hcore (j : Fin n) (u : Time) (hu : u ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)) :
      |(∑ i ∈ core, Y i u ω)-(∑ i ∈ core, Y i (tsaiTimeGrid T n j.castSucc) ω)| ≤ CW*W := by
    by_cases hd : 0 < g.cut
    · exact hwindow k hcommon C D hC hD.le L M M g hd hneighbor hmass hnonneg hinc j u hu
    · have hempty : core = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro H
        exact hd ((g.core_nonempty_iff hm hm0).mp H)
      simp only [hempty, Finset.sum_empty, sub_self, abs_zero]
      exact mul_nonneg hCW hW
  have hcoreall := tsai_grid_displacement_bound hT hn (fun u => ∑ i ∈ core, Y i u ω)
    (mul_nonneg hCW hW) hcore
  have hfringe (u : Time) (hu : u ≤ T) :
      |∑ i ∈ fringe, (Y i u ω-realGaps x i)| ≤ (2*C*D)*W := by
    have hFu := g.fringe_mass_le (fun i => (hy.2.1 i u).le) (hmass u hu)
    have hF₀ := g.fringe_mass_le (fun i => (hx.1 i).le) hinit
    rw [Finset.sum_sub_distrib]
    have hdiff := abs_sub (∑ i ∈ fringe, Y i u ω) (∑ i ∈ fringe, realGaps x i)
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (hy.2.1 i u).le),
      abs_of_nonneg (Finset.sum_nonneg fun i _ => (hx.1 i).le)] at hdiff
    have hcover' := mul_le_mul_of_nonneg_left hcover hC
    nlinarith
  exact buffered_core_fringe_displacement_bound (Ccore := (n : ℝ)*CW) g
    (fun u i => Y i u ω) (realGaps x) (fun i _ => hy.2.2.1 i)
    (fun u hu => by simpa only [mul_assoc] using hcoreall u hu) hfringe t ht

end

/-- Tsai Lemma 6.4 in precisely the compact-time density form required by
Assiotis–Li after (8.20). -/
theorem tsaiGapDensityPropagationInput : TsaiGapDensityPropagationInput := by
  intro Ω m P hP F B Y β κ ρ p x hβ hκ hκ1 hρ hp hB hx hY hlo
  have hxR : RegularGaps κ ρ p (realGaps (rowReflection x)) := by
    simpa only [show realGaps (rowReflection x) = gapReflection (realGaps x) from
      funext (realGaps_rowReflection x)] using hx.reflection
  have hLowerR : ∀ᵐ ω ∂P, UniformTsaiBlockLowerDensity κ (ρ/2)
      (fun t i => gapFieldReflection Y i t ω) := hlo.mono (fun _ h => h.reflection hκ hκ1)
  have hor (n : ℕ) : 0 < ((n+1 : ℕ) : Time) := by positivity
  have hplus (n : ℕ) := hY.ae_tsai_positive_density_displacement hB hβ hκ hκ1 hρ hx hlo
    ((n+1 : ℕ) : Time) (hor n)
  have hminus (n : ℕ) := hY.reflection.ae_tsai_positive_density_displacement hB.reflection
    hβ hκ hκ1 hρ hxR hLowerR ((n+1 : ℕ) : Time) (hor n)
  filter_upwards [hY.2, ae_all_iff.mpr hplus, ae_all_iff.mpr hminus] with ω hy hPlus hMinus
  intro T
  let n := ⌈(T : ℝ)⌉₊
  have hT : T ≤ ((n+1 : ℕ) : Time) := by
    have h := Nat.le_ceil (T : ℝ)
    apply NNReal.coe_le_coe.mp
    push_cast
    dsimp [n]
    linarith
  obtain ⟨Apos, hApos, hforward⟩ := hPlus n
  obtain ⟨Aneg, hAneg, hbackward⟩ := hMinus n
  obtain ⟨hxpos, D, C, hgap⟩ := hx
  let a := 1-κ
  let A := Apos+Aneg
  refine ⟨2*A + D, ?_⟩
  intro t ht m hm
  have hz : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hzpos := abs_pos.mpr hz
  have ha : 0 < a := by dsimp [a]; linarith
  have hmove :
      |gapPrimitive (fun i => Y i t ω) m-gapPrimitive (realGaps x) m| ≤ A*(1+|(m : ℝ)|^a) := by
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hW : 0 ≤ 1+|(m : ℝ)|^a := by positivity
    rcases lt_or_gt_of_ne hm with hmneg | hmpos
    · have hh := hbackward t (ht.trans hT) (-m) (by omega)
      simp only [gapFieldReflection, realGaps_rowReflection, Int.cast_neg, abs_neg] at hh
      rw [sum_Ico_gap_reflection (fun i => Y i t ω-realGaps x i) 0 (-m), neg_neg, neg_zero] at hh
      rw [gapPrimitive_of_nonpos _ hmneg.le, gapPrimitive_of_nonpos _ hmneg.le]
      rw [Finset.sum_sub_distrib] at hh
      rw [neg_sub_neg, abs_sub_comm]
      exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hW)
    · have hh := hforward t (ht.trans hT) m hmpos
      rw [gapPrimitive_of_nonneg _ hmpos.le, gapPrimitive_of_nonneg _ hmpos.le]
      rw [Finset.sum_sub_distrib] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hW)
  have hinitial : |gapPrimitive (realGaps x) m-ρ*m| ≤ D*|(m : ℝ)|^a := by
    rw [gapPrimitive_realGaps]
    exact hgap.particle_deviation hxpos hm
  have h1 : 1 ≤ |(m : ℝ)| := by exact_mod_cast (Int.one_le_abs hm)
  have hW : 1 ≤ |(m : ℝ)|^a := Real.one_le_rpow h1 ha.le
  have hdev : |gapPrimitive (fun i => Y i t ω) m-ρ*m| ≤ (2*A+D)*|(m : ℝ)|^a := by
    calc
      _ ≤ |gapPrimitive (fun i => Y i t ω) m-gapPrimitive (realGaps x) m| +
          |gapPrimitive (realGaps x) m-ρ*m| := abs_sub_le _ _ _
      _ ≤ A*(1+|(m : ℝ)|^a)+D*|(m : ℝ)|^a := add_le_add hmove hinitial
      _ ≤ _ := by dsimp [A]; nlinarith
  let z := gapPrimitive (fun i => Y i t ω)
  have hzGap : ∀ i, 0 < realGaps z i := by
    simpa only [z, realGaps_gapPrimitive] using fun i => hy.2.1 i t
  have haverage : gapAverage (fun i => Y i t ω) 1 m * (m : ℝ) = z m := by
    simpa only [z, realGaps_gapPrimitive, gapPrimitive_zero, sub_zero] using
      gapAverage_realGaps_mul_label hzGap hm
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hzpos a)
  change |(m : ℝ)|^κ * |gapAverage (fun i => Y i t ω) 1 m-ρ| * |(m : ℝ)|^a ≤ _
  rw [mul_right_comm, ← Real.rpow_add hzpos, show κ+a = 1 by dsimp [a]; ring,
    Real.rpow_one, ← abs_mul, mul_comm (m : ℝ), sub_mul, haverage]
  exact hdev

end InfiniteDyson
