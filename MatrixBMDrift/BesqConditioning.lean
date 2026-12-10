module

public import MatrixBMDrift.BesqDeterminantPositivity
public import MatrixBMDrift.Section3Conditioning
public import MatrixBMDrift.WideBesqLaplace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

/-- For an admissible wide BESQ family, the proved asymptotic ordering and
strict positivity of the BESQ determinant discharge the two corresponding
inputs of Section 3. The scalar-law and joint Feller inputs remain explicit. -/
theorem besq_conditioning_of_admissible_and_feller {n : ℕ} (D : DiffusionFamily)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : Chamber n) (hI : D.interval = Ioi 0)
    (hp : D.p = besqDensity (δ / 2 - 1)) (hψ : D.eigenfunction = besselPhi (δ / 2 - 1))
    (hD : D.IsAdmissible) (hwide : ∀ r ≥ 0, IsWideBESQ δ r (D.paths r))
    (hFeller : D.BaseIndependentJointFeller n) :
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x : Chamber n,
        let P := independentLaw (fun i => D.paths (μ.val i / 2)) x.val
        let A := noCollision (n := n) (Ioi 0)
        0 < P A ∧ HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ (x : Chamber n) (t : Time), 0 < t →
        HasDensityOn (Q.kernel t x.val) volume (positiveChamber n)
          (driftSpectralDensity (δ / 2 - 1) μ.val t x.val) := by
  let rate : Row n := fun i => μ.val i / 2
  have hν : 0 ≤ δ / 2 - 1 := by linarith
  have hr : ∀ i, 0 ≤ rate i := fun i => div_nonneg (μ.property.1 i).le (by norm_num)
  have hrPos : ∀ i, 0 < rate i := fun i => div_pos (μ.property.1 i) (by norm_num)
  have hrm : StrictMono rate := μ.property.2.div_const (by norm_num)
  have hAO : D.AsymptoticallyOrdered := by
    intro r₁ r₂ h₁ h₁₂ x₁ hx₁ x₂ hx₂
    rw [hI] at hx₁ hx₂
    exact (hwide _ h₁).tendsto_ordered_pair (hwide _ (h₁.trans h₁₂.le)) hδ h₁ h₁₂
      (mem_Ioi.mp hx₁).le (mem_Ioi.mp hx₂).le
  have hKill : ∀ x ∈ orderedIn D.interval n, ∃ t : Time, 0 < t ∧
      ∀ᵐ y ∂(volume.restrict (orderedIn D.interval n)),
        0 < (Matrix.of fun i j => D.p t (x i) (y j)).det := by
    intro x hx
    refine ⟨1, zero_lt_one, ?_⟩
    rw [hI] at hx ⊢
    rw [hp]
    filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    exact det_besqDensity_pos hν 1 zero_lt_one x y hx.2 hy.2 hx.1 hy.1
  obtain ⟨Q, hQ, hd⟩ := section3_conditioning_of_feller_and_killed_pos
    D rate hD hAO hrm hr hFeller hKill
  rw [hI] at hQ hd
  refine ⟨Q, ?_, ?_⟩
  · intro x
    obtain ⟨hpos, hsurv, hlaw⟩ := hQ x.val x.property
    refine ⟨?_, hlaw⟩
    rw [hsurv]
    exact ENNReal.ofReal_pos.mpr (div_pos hpos (Finset.prod_pos fun i _ =>
      (hD.2 _ (hr i)).2.2.1 _ (hI.ge (x.property.1 i))))
  · intro x t ht
    apply (hd x.val x.property t ht).congr_ae
    filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    have hdet := (det_besselPhi_pos hν rate x.val hrm x.property.2 hrPos x.property.1).ne'
    rw [generalConditionedDensity, hψ, hp, determinantH, determinantH,
      driftSpectralDensity_of_strictMono _ _ μ.property.2 x.property.2 hy.2 hdet]
    have hsum : ∑ i, rate i = (∑ i, μ.val i) / 2 := by
      simp only [rate, Finset.sum_div]
    rw [hsum]
    congr 2
    ring_nf

end MatrixBMDrift
