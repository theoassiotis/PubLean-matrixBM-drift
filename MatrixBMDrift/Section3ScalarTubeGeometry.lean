module

public import MatrixBMDrift.Section3ScalarTube

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

private theorem scalar_clip_dist_le (s t T : Time) :
    dist (min s T) (min t T) ≤ dist s t := by
  change |((min s T : Time) : ℝ) - ((min t T : Time) : ℝ)| ≤ |(s : ℝ)-(t : ℝ)|
  simp only [NNReal.coe_min]
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg ((s : ℝ)-(t : ℝ)))] using
    abs_min_sub_min_le_max (s : ℝ) T t T

private theorem scalar_grid_step_dist (k : ℕ) (d : Time) :
    dist (((k+1 : ℕ) : Time)*d) ((k : Time)*d) = (d : ℝ) := by
  change |((((k+1 : ℕ) : Time)*d : Time) : ℝ) - (((k : Time)*d : Time) : ℝ)| = _
  have he : ((((k+1 : ℕ) : Time)*d : Time) : ℝ) -
      (((k : Time)*d : Time) : ℝ) = (d : ℝ) := by push_cast; ring
  rw [he]
  exact abs_of_nonneg d.property

/-- A continuous interior path admits finitely many overlapping, padded static
boxes whose path event is contained in its prescribed uniform tube. -/
theorem exists_scalarTubeChain_subset {I : Set ℝ} (hIopen : IsOpen I)
    (γ : RealPath) (T : Time) (hγ : ∀ s ≤ T, γ.val s ∈ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : Time) (c : ℕ → ℝ) (a r : ℝ) (N : ℕ),
      0 < d ∧ 0 < r ∧ r < a ∧ 0 < N ∧ c 0 = γ.val 0 ∧
      (∀ k, Icc (c k-a) (c k+a) ⊆ I) ∧
      (∀ k, dist (c (k+1)) (c k) < a) ∧
      scalarTubeChain d c a r 0 N ⊆ scalarCompactTube γ T ε := by
  have hIcc : Icc (0 : Time) T = Iic T := by ext t; simp
  have hcompact : IsCompact (Iic T) := hIcc ▸ isCompact_Icc
  let C := γ.val '' Iic T
  have hC : IsCompact C := hcompact.image γ.property
  obtain ⟨η,hη,hηI⟩ := hC.exists_thickening_subset_open hIopen (by
    rintro z ⟨s,hs,rfl⟩
    exact hγ s hs)
  let a := min (η/2) (ε/4)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haη : a < η := (min_le_left _ _).trans_lt (by linarith)
  have haε : a+a < ε := by have h := min_le_right (η/2) (ε/4); dsimp [a]; linarith
  have huc := hcompact.uniformContinuousOn_of_continuous γ.property.continuousOn
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp huc a ha
  let d : Time := ⟨δ/2, by positivity⟩
  have hd : 0 < d := by change (0 : ℝ) < δ/2; positivity
  have hdδ : (d : ℝ) < δ := by change δ/2 < δ; linarith
  let c (k : ℕ) := γ.val (min ((k : Time)*d) T)
  obtain ⟨N,hN⟩ := exists_lt_nsmul hd T
  have hNT : T < (N : Time)*d := by simpa only [nsmul_eq_mul] using hN
  have hNpos : 0 < N := by
    by_contra hn
    have hNz : N = 0 := by omega
    subst N
    simpa using hNT
  refine ⟨d,c,a,a/2,N,hd,by positivity,by linarith,hNpos,?_,?_,?_,?_⟩
  · simp [c]
  · intro k z hz
    apply hηI
    apply Metric.mem_thickening_iff.mpr
    refine ⟨c k, ⟨min ((k : Time)*d) T, min_le_right _ _, rfl⟩, ?_⟩
    have hz' : |z-c k| ≤ a := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (show dist z (c k) ≤ a by simpa only [Real.dist_eq] using hz').trans_lt haη
  · intro k
    apply hmod _ (min_le_right _ _) _ (min_le_right _ _)
    exact ((scalar_clip_dist_le _ _ _).trans_eq (scalar_grid_step_dist k d)).trans_lt hdδ
  · intro w hw s hs
    obtain ⟨k,hk,hkl,hku,hbox⟩ := scalarTubeChain_slice hNpos hw (hs.trans hNT.le)
    have hkT : (k : Time)*d ≤ T := hkl.trans hs
    have hdist : dist (min ((k : Time)*d) T) s ≤ (d : ℝ) := by
      rw [min_eq_left hkT]
      change |(((k : Time)*d : Time) : ℝ)-(s : ℝ)| ≤ (d : ℝ)
      rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hkl))]
      have hku' : (s : ℝ) ≤ (((k+1 : ℕ) : Time)*d : Time) := NNReal.coe_le_coe.mpr hku
      push_cast at hku' ⊢
      linarith
    have hγdist : dist (c k) (γ.val s) < a :=
      hmod _ (min_le_right _ _) s hs (hdist.trans_lt hdδ)
    have hwc : dist (w.val s) (c k) < a := by
      rw [Real.dist_eq]
      apply abs_lt.mpr
      simp only [Nat.zero_add] at hbox
      constructor <;> linarith [hbox.1,hbox.2]
    exact (dist_triangle _ (c k) _).trans_lt ((add_lt_add hwc hγdist).trans haε)

/-- Static killed support and deterministic restart imply literal scalar tube
support, for every compact horizon, including zero. -/
theorem scalarCompactTube_pos_of_staticSupport {K : Kernel ℝ RealPath} {I : Set ℝ}
    (hIopen : IsOpen I) (hS : ScalarStaticCompactSupport K I)
    (hR : ∀ x ∈ I, HasScalarDeterministicPathRestart (K x) K)
    (γ : RealPath) (T : Time) (hγ : ∀ s ≤ T, γ.val s ∈ I)
    {ε : ℝ} (hε : 0 < ε) :
    0 < K (γ.val 0) (scalarCompactTube γ T ε) := by
  obtain ⟨d,c,a,r,N,hd,hr,hra,_,hc,hI,hstep,hsub⟩ :=
    exists_scalarTubeChain_subset hIopen γ T hγ hε
  have hpos := scalarTubeChain_pos hS hR hd hr hra hI hstep 0 N
    (x := γ.val 0) (by rw [hc,dist_self]; exact hr)
  exact hpos.trans_le (measure_mono hsub)

/-- Receiving form for the supplied base path laws. -/
theorem DiffusionFamily.scalarCompactTubePositiveAt_of_staticSupport
    (D : DiffusionFamily) (K : Kernel ℝ RealPath)
    (hIdent : ∀ x ∈ D.interval, K x = D.paths 0 x)
    (hS : ScalarStaticCompactSupport K D.interval)
    (hR : ∀ x ∈ D.interval, HasScalarDeterministicPathRestart (K x) K)
    (x : ℝ) (T : Time) : D.ScalarCompactTubePositiveAt x T := by
  intro γ hγ0 hγ ε hε
  have hx : x ∈ D.interval := hγ0 ▸ hγ 0 bot_le
  rw [← hIdent x hx, ← hγ0]
  exact scalarCompactTube_pos_of_staticSupport D.isOpen_interval hS hR γ T hγ hε

end MatrixBMDrift
