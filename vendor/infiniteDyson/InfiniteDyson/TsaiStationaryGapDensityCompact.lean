module

public import InfiniteDyson.TsaiStationaryGapDensityAverages
public import InfiniteDyson.UpperEnvelopeLowerDensity

/-! The finite-time-cover part of Tsai, arXiv:1405.6692v3, Lemmas 5.3–5.4.
An endpoint density and a small forward-displacement average give a common
lower density for every time in the covered interval. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

theorem gapAverage_one_sub (l q : ℤ → ℝ) (m : ℤ) :
    gapAverage (fun i => l i-q i) 1 m = gapAverage l 1 m-gapAverage q 1 m := by
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one, Finset.sum_sub_distrib, sub_div]

/-- The finite cover argument is entirely deterministic and imposes no
continuity of the limiting field. The comparison can come from the
forward Bessel bound by taking the later endpoint of a short interval. -/
theorem tsai_fixed_density_finite_cover
    {J : Type*} [Finite J] {γ ε : ℝ} (hε : 0 < ε)
    (T : Time) (z : Time → ℤ → ℝ) (e : J → Time) (Q : J → ℤ → ℝ)
    (hcover : ∀ t ≤ T, ∃ j, ∀ i, z (e j) i-z t i ≤ Q j i)
    (hden : ∀ j, TsaiFixedGapLowerDensity γ (z (e j)))
    (hsmall : ∀ j, ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      gapAverage (Q j) 1 m ≤ ε/2) :
    ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ∀ t ≤ T, γ-ε ≤ gapAverage (z t) 1 m := by
  classical
  letI := Fintype.ofFinite J
  choose Md hMd using fun j => hden j (ε/2) (by positivity)
  choose Ms hMs using hsmall
  let M : ℕ := Finset.univ.sup (fun j => max (Md j) (Ms j))
  refine ⟨M, ?_⟩
  intro m hm hm0 t ht
  obtain ⟨j,hj⟩ := hcover t ht
  have hM : max (Md j) (Ms j) ≤ M := Finset.le_sup (f := fun j => max (Md j) (Ms j)) (Finset.mem_univ j)
  have hd := hMd j m ((le_max_left _ _).trans (hM.trans hm)) hm0
  have hs := hMs j m ((le_max_right _ _).trans (hM.trans hm)) hm0
  have hc := gapAverage_one_mono hj m
  rw [gapAverage_one_sub] at hc
  linarith

/-- Compact-time lower density follows from arbitrarily small finite-cover
displacement controls and fixed-time density at the chosen endpoints. -/
theorem uniformGapLowerDensity_of_finite_endpoint_controls
    {γ : ℝ} {z : Time → ℤ → ℝ}
    (h : ∀ (T : Time) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (e : Fin n → Time) (Q : Fin n → ℤ → ℝ),
        (∀ t ≤ T, ∃ j, ∀ i, z (e j) i-z t i ≤ Q j i) ∧
        (∀ j, TsaiFixedGapLowerDensity γ (z (e j))) ∧
        (∀ j, ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
          gapAverage (Q j) 1 m ≤ ε/2)) :
    UniformGapLowerDensity γ z := by
  intro T ε hε
  obtain ⟨n,e,Q,hcover,hden,hsmall⟩ := h T ε hε
  exact tsai_fixed_density_finite_cover hε T z e Q hcover hden hsmall

/-- The endpoint displacement bound passes to a pointwise limiting array.
No uniform convergence in time is required. -/
theorem tsai_endpoint_displacement_of_pointwise_limit
    {Q : ℕ → Time → ℤ → ℝ} {z : Time → ℤ → ℝ} {s t : Time} {b : ℤ → ℝ}
    (hlim : ∀ u i, Tendsto (fun n => Q n u i) atTop (𝓝 (z u i)))
    (hbound : ∀ n i, Q n t i-Q n s i ≤ b i) :
    ∀ i, z t i-z s i ≤ b i := by
  intro i
  exact le_of_tendsto ((hlim t i).sub (hlim s i)) (Eventually.of_forall (fun n => hbound n i))

end InfiniteDyson
