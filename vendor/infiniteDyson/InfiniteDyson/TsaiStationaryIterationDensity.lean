module

public import InfiniteDyson.TsaiStationaryGapRows
public import InfiniteDyson.TsaiStationaryIterationDrift
public import InfiniteDyson.TsaiStationaryGapDensityConvergence

/-! Fixed-time lower density of a stationary ordered successor in
Tsai Lemma 5.3(i), using genuine exterior costs and their subsequence. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

theorem ae_tsaiFixedGapLowerDensity_of_stationary_step
    {Z Y : Particles TsaiBrownianSample} {β γ ρ : ℝ}
    (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hZa : ∀ i, StronglyAdapted CountableBrownianBasis.jointFiltration (Z i))
    (hYa : ∀ i, StronglyAdapted CountableBrownianBasis.jointFiltration (Y i))
    (hZs : TsaiStationaryGapRow Z) (hYs : TsaiStationaryGapRow Y)
    (hZ : ∀ᵐ ω ∂tsaiBrownianProduct, UniformGapLowerDensity ρ (fun t j => Z j t ω) ∧
      (∀ t j, 0 < Z j t ω) ∧ (∀ j, Continuous (fun t => Z j t ω)))
    (hY : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, Continuous (fun t => Y i t ω) ∧
      (∀ t, 0 < Y i t ω) ∧
      TsaiForcedGapEquation β γ (fun t => ω (i+1) t - ω i t)
        (fun t => Y i t ω) (fun u t => tsaiGapCompression i u (fun j => Z j t ω)))
    (hYZ : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ t j, Y j t ω ≤ Z j t ω)
    (T : Time)
    (hUp : ∀ᵐ ω ∂tsaiBrownianProduct, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ≤ T, ∀ m, m ≠ 0 → gapAverage (fun j => Z j t ω) 1 m ≤ M)
    (hInt : (∫⁻ ω, ENNReal.ofReal (Y 0 T ω) ∂tsaiBrownianProduct) ≠ ∞) :
    ∀ᵐ ω ∂tsaiBrownianProduct, TsaiFixedGapLowerDensity γ (fun i => Y i T ω) := by
  have hZ' (m : ℤ) := (tsaiBrownianShift_measurePreserving m).quasiMeasurePreserving.ae hZ
  have hShift := ae_all_iff.mpr hZ'
  have hCov := ae_all_iff.mpr hZs
  have hB := scalarWienerLaw_countableBrownianFamily
  have hNoise : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ j : ℤ,
      K ≤ j.natAbs → j ≠ 0 →
        |ω (max 0 j) T - ω (min 0 j) T| ≤ ε * |(j : ℝ)| :=
    hB.ae_signed_boundary_sublinear.mono fun ω h ε hε => by
      obtain ⟨K,hK⟩ := h T ε hε
      exact ⟨K,fun j hj hj0 => hK j hj hj0 T le_rfl⟩
  have hAux (k : ℕ → ℤ) (hk : ∀ n, (k n).natAbs = n) :
      ∀ᵐ ω ∂tsaiBrownianProduct, ∀ L : ℝ≥0∞,
        Tendsto (fun n => ENNReal.ofReal (gapAverage (fun i => Y i T ω) 1 (k n))) atTop (𝓝 L) →
        ENNReal.ofReal γ ≤ L := by
    obtain ⟨u,hu,hU⟩ := exists_tsaiStationaryExteriorCosts_subsequence Z hZa ρ hρ hZ T hUp k
      (by simp_rw [hk]; exact tendsto_id)
    filter_upwards [hU,hZ,hY,hYZ,hShift,hCov,hNoise]
      with ω ⟨hEL,hER⟩ hz hy hyz hshift hcov hN
    intro L hL
    let j (n : ℕ) := k (u n)
    have hj (n : ℕ) : (j n).natAbs = u n := hk _
    have hJn : ∀ᶠ n in atTop, j n ≠ 0 := by
      filter_upwards [(tendsto_atTop.mp hu.tendsto_atTop 1)] with n hn
      intro h0
      have h := hj n
      rw [h0, Int.natAbs_zero] at h
      omega
    let noise (n : ℕ) := (ω (max 0 (j n)) T - ω (min 0 (j n)) T) / |((j n) : ℝ)|
    have hNl : Tendsto noise atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K,hK⟩ := hN (ε/2) (half_pos hε)
      filter_upwards [hJn,tendsto_atTop.mp hu.tendsto_atTop K] with n hn hKn
      have hA := hK (j n) (by rwa [hj]) hn
      have hpos : 0 < |((j n) : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
      have hle : |noise n| ≤ ε/2 := by
        change abs ((ω (max 0 (j n)) T - ω (min 0 (j n)) T) / |((j n) : ℝ)|) ≤ _
        rw [abs_div, abs_abs]
        exact (div_le_iff₀ hpos).mpr hA
      simp only [Real.dist_eq, sub_zero]
      linarith
    let v (n : ℕ) := γ + noise n -
      β * (tsaiOriginExteriorCost Z (j n) T ω +
        tsaiOriginExteriorCost Z (-j n) T (tsaiBrownianShift (j n) ω))
    have hv : Tendsto v atTop (𝓝 γ) := by
      simpa only [add_zero,mul_zero,sub_zero] using
        (hNl.const_add γ).sub ((hEL.add hER).const_mul β)
    have hineq : ∀ᶠ n in atTop, ENNReal.ofReal (v n) ≤
        ENNReal.ofReal (gapAverage (fun i => Y i T ω) 1 (j n)) := by
      filter_upwards [hJn] with n hn
      have eLeft := tsaiOriginExteriorCost_eq_integral ω hρ hz.1 hz.2.1 hz.2.2 (j n) T
      have hz' := hshift (j n)
      have eRight := tsaiOriginExteriorCost_eq_integral (tsaiBrownianShift (j n) ω)
        hρ hz'.1 hz'.2.1 hz'.2.2 (-j n) T
      have hD : UniformGapLowerDensity ρ (fun t i => Z (i+j n) t ω) := by
        simpa only [hcov] using hz'.1
      apply ENNReal.ofReal_le_ofReal
      simpa only [v, noise, eLeft,eRight,hcov] using
        tsai_gapAverage_lower_of_ordered_iteration hz.1 hρ hβ hz.2.1 hz.2.2
          (fun t i => (hy i).2.1 t) (fun i => (hy i).1) hyz (fun i t => ω i t)
          (fun i => (hy i).2.2) (j n) hn hD T
    exact le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal hv)
      (hL.comp hu.tendsto_atTop) hineq
  have hLp := hAux (fun n => (n : ℤ)) (fun n => Int.natAbs_natCast n)
  have hLn := hAux (fun n => -(n : ℤ)) (fun n => by simp)
  have hM (i : ℤ) : Measurable (Y i T) :=
    ((hYa i T).mono (CountableBrownianBasis.jointFiltration.le T)).measurable
  have hYlim := ae_exists_stationary_signed_gapAverage_limits hM
    (hY.mono fun _ h i => ((h i).2.1 T).le)
    (fun k => (hYs k).mono fun _ h i => h i T) hInt
  filter_upwards [hLp,hLn,hYlim,hY] with ω hp hn ⟨Lp,Ln,hp',hn'⟩ hy
  apply (tsaiFixedGapLowerDensity_iff_signed_liminf (fun i => ((hy i).2.1 T).le)).mpr
  rw [show (fun (k : ℕ) => tsaiStationaryGapAverage (fun i => ENNReal.ofReal (Y i T ω)) (k : ℤ)) =
      (fun k : ℕ => ENNReal.ofReal (gapAverage (fun i => Y i T ω) 1 (k : ℤ))) by
        funext k; exact tsaiStationaryGapAverage_ofReal (fun i => ((hy i).2.1 T).le) _,
    show (fun (k : ℕ) => tsaiStationaryGapAverage (fun i => ENNReal.ofReal (Y i T ω)) (-(k : ℤ))) =
      (fun k : ℕ => ENNReal.ofReal (gapAverage (fun i => Y i T ω) 1 (-(k : ℤ)))) by
        funext k; exact tsaiStationaryGapAverage_ofReal (fun i => ((hy i).2.1 T).le) _,
    hp'.liminf_eq, hn'.liminf_eq]
  exact ⟨hp _ hp',hn _ hn'⟩

end
end InfiniteDyson
