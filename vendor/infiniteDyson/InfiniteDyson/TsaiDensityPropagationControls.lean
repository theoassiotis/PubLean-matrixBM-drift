module

public import InfiniteDyson.TsaiDensityPropagationDrift

/-! The common time-grid event in Tsai, arXiv:1405.6692v3, Lemma 6.4.
The assumed fixed-scale lower bound replaces any prior regularity of the
solution. The upper block mass follows from the initial regular gaps and the
whole-horizon Bessel comparison (3.8), (6.18)–(6.19), (6.33). -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Initial discrepancy gives a bound on the average mass of every block,
including initial configurations with individual unbounded gaps. -/
theorem RegularGaps.exists_tsai_initial_block_mass_cap {κ ρ p : ℝ} {l : ℤ → ℝ}
    (hl : RegularGaps κ ρ p l) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℤ,
      (∑ i ∈ tsaiGapBlock (1/κ) k b, l i) ≤ C*(tsaiGapBlock (1/κ) k b).card := by
  obtain ⟨hpos, D, M, hgap⟩ := hl
  let θ := 1/κ
  let D₀ := max D 0
  have hθ : 1 < θ := (lt_div_iff₀ hκ).mpr (by simpa)
  have hθa : θ*(1-κ) = θ-1 := by unfold θ; field_simp
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hd (i : ℤ) : |gapPrimitive l i-ρ*i| ≤ D₀*|(i : ℝ)|^(1-κ) := by
    by_cases hi : i = 0
    · simp only [hi, gapPrimitive_zero, Int.cast_zero, mul_zero, sub_zero, abs_zero]
      positivity
    · have hg : GapControls κ ρ p (realGaps (gapPrimitive l)) D M := by simpa using hgap
      have hp : ∀ j, 0 < realGaps (gapPrimitive l) j := by simpa using hpos
      have hh := hg.particle_deviation hp hi
      rw [gapPrimitive_zero, sub_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨ρ + 2*(2 : ℝ)^θ*D₀/(k : ℝ), by positivity, ?_⟩
  intro b
  have h := le_of_abs_le (abs_tsaiGapBlock_mass_sub_le hθ (by linarith : 0 ≤ 1-κ)
    hθa hk hD₀ hd b)
  change intervalGapMass l (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)) ≤ _
  nlinarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The block and anchor estimates needed by Lemma 6.4 follow on one
probability-one event from its assumed lower block density, along with
the uniform upper mass and the forward comparison on each time interval. -/
theorem LowerDensityGapSolution.exists_tsai_density_block_controls
    {F : Filtration Time m} {B Y : Particles Ω}
    {β κ ρ p : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β (ρ/2) x) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hx : RegularGaps κ ρ p (realGaps x))
    (hlower : ∀ᵐ ω ∂P, UniformTsaiBlockLowerDensity κ (ρ/2) (fun t i => Y i t ω))
    (T : Time) (hT : 0 < T) :
    ∃ n : ℕ, 0 < n ∧ ∃ Q : Fin (n+1) → Particles Ω, ∀ᵐ ω ∂P, ∃ k : ℕ,
      TsaiCommonBlockBounds κ (2*ρ/3) β T n Q Y B k ω ∧
      (∃ C : ℝ, 0 ≤ C ∧
        (∀ b : ℤ, (∑ i ∈ tsaiGapBlock (1/κ) (k+2) b, realGaps x i) ≤
          C*(tsaiGapBlock (1/κ) (k+2) b).card) ∧
        (∀ t ≤ T, ∀ b : ℤ, (∑ i ∈ tsaiGapBlock (1/κ) (k+2) b, Y i t ω) ≤
          C*(tsaiGapBlock (1/κ) (k+2) b).card)) ∧
      (∀ j : Fin n, ∀ t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ),
        ∀ i : ℤ, Y i t ω - Y i (tsaiTimeGrid T n j.castSucc) ω ≤
          besselPrefixSup (fun v => Q j.castSucc i v ω) 0 (T/(n : Time))) ∧
      (∀ j : Fin n, ∀ i : ℤ,
        0 ≤ besselPrefixSup (fun v => Q j.castSucc i v ω) 0 (T/(n : Time))) := by
  let ρ' := 2*ρ/3
  have hρ' : 0 < ρ' := by dsimp [ρ']; positivity
  have hβ0 : 0 ≤ β := by linarith
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_bessel_prefix_horizon β
    (show 0 < ρ'/4 by positivity)
  obtain ⟨n, hn, hwidth⟩ := exists_tsai_time_grid_fine T hδ
  obtain ⟨Q, hQa, hQ, _⟩ := hB.exists_countable_shifted_bessel_gaps β hβ (tsaiTimeGrid T n)
  have hQ' : ∀ᵐ ω ∂P, ∀ j i, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i+1) t ω -
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω := by
    simpa only [brownianShift] using hQ
  have hcap := hsmall (T/(n : Time)) hwidth
  have hs := hB.ae_tsai_block_controls (a := ρ'/4) hβ0 hθ (tsaiTimeGrid T n) Q hQa
    (fun j i => hQ'.mono fun ω h => h j i) (T/(n : Time)) T hT hcap
  have hgrid (j : Fin n) : tsaiTimeGrid T n j.castSucc ≤ tsaiTimeGrid T n j.succ :=
    (tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le
  have hcomp := ae_all_iff.mpr (fun j : Fin n => hY.ae_elapsed_bessel_bounds hβ0
    (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ) (T/(n : Time)) (hgrid j)
    (by rw [tsaiTimeGrid_elapsed T hn j]) (Q j.castSucc)
    (fun i => hQ'.mono fun ω h => h j.castSucc i))
  have hQzero (i : ℤ) : ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B 0 (i+1) t ω - brownianShift B 0 i t ω) (fun t => Q 0 i t ω) ∧
        ∀ t, 0 < t → 0 < Q 0 i t ω := by
    simpa only [tsaiTimeGrid_zero] using hQ'.mono (fun ω h => h 0 i)
  have hwhole := hY.ae_elapsed_bessel_bounds hβ0 0 T T zero_le
    (by simp) (Q 0) hQzero
  refine ⟨n, hn, Q, ?_⟩
  filter_upwards [hY.2, hQ', hcomp, hwhole, hs, hlower] with ω hy hq hqstep hqwhole hBs hlo
  obtain ⟨Ks, hKs⟩ := hBs
  obtain ⟨Kl, _, hKl⟩ := hlo T
  let k := max Ks Kl
  have hkl : Kl ≤ k+2 := (show Kl ≤ k from le_max_right _ _).trans (Nat.le_add_right _ _)
  have hks := hKs k (le_max_left _ _)
  let block := tsaiGapBlock (1/κ) (k+2)
  let boundary := tsaiBlockBoundary (1/κ) (k+2)
  have hl (b : ℤ) (t : Time) (ht : t ≤ T) : (3*ρ'/4)*(block b).card ≤
      intervalGapMass (fun i => Y i t ω) (boundary b) (boundary (b+1)) := by
    have he : 3*ρ'/4 = ρ/2 := by dsimp [ρ']; ring
    rw [he]
    exact hKl (k+2) hkl b t ht
  have hmin (j : Fin n) (b : ℤ) : (ρ'/2)*(block b).card ≤
      intervalGapMass (fun i => tsaiIntervalInf T n Y j i ω) (boundary b) (boundary (b+1)) :=
    tsai_intervalInf_block_lower (fun i t => Y i t ω)
      (fun i => besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T/(n : Time)))
      (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)
      (fun b => hl b _ (tsaiTimeGrid_le T hn j.succ))
      (fun b => (hks b).1 j.castSucc) (fun i => (hqstep j i).2) b
  have hmin0 (j : Fin n) (i : ℤ) : 0 ≤ tsaiIntervalInf T n Y j i ω :=
    gapPrefixInf_nonneg (hgrid j) (fun t => (hy.2.1 i t).le)
  have hcommon : TsaiCommonBlockBounds κ ρ' β T n Q Y B k ω :=
    ⟨hl, (fun b j => (hks b).1 j.castSucc), (fun b => (hks b).2.1 0),
      (fun b => (hks b).2.2), (fun b j => hmin j b),
      (fun b j => exists_tsai_intervalInf_anchors hθ (by omega) hρ' _ (hmin0 j) (hmin j) b),
      fun j i => ⟨hmin0 j i, fun t ht => gapPrefixInf_le (hy.1 i) ht⟩⟩
  obtain ⟨C₀, hC₀, hmass⟩ := hx.exists_tsai_initial_block_mass_cap hκ hκ1 hρ
    (show 2 ≤ k+2 by omega)
  have hCw : 0 ≤ tsaiWholeMassCap β T := by
    dsimp only [tsaiWholeMassCap]
    positivity [brownianPrefixMeanConstant_nonneg]
  refine ⟨k, hcommon, ⟨C₀+tsaiWholeMassCap β T, by positivity, ?_, ?_⟩, ?_, ?_⟩
  · intro b
    exact (hmass b).trans (mul_le_mul_of_nonneg_right
      (by linarith : C₀ ≤ C₀+tsaiWholeMassCap β T)
      (Nat.cast_nonneg (α := ℝ) (block b).card))
  · intro t ht b
    let q := fun i => besselPrefixSup (fun v => Q 0 i v ω) 0 T
    have hsum := Finset.sum_le_sum (s := block b) (g := fun i => realGaps x i + q i)
      (f := fun i => Y i t ω) (fun i _ => by
        have hh := (hqwhole i).1 t ⟨zero_le, ht⟩
        rw [hy.2.2.1 i] at hh
        dsimp only [q]
        linarith)
    rw [Finset.sum_add_distrib] at hsum
    have hh : (∑ i ∈ block b, q i) ≤ tsaiWholeMassCap β T*(block b).card := (hks b).2.1 0
    change (∑ i ∈ block b, Y i t ω) ≤ _
    nlinarith [hmass b]
  · exact fun j t ht i => (hqstep j i).1 t ht
  · exact fun j i => besselPrefixSup_zero_nonneg (hq j.castSucc i).1.1 (hq j.castSucc i).1.2.1 _

end
end InfiniteDyson
