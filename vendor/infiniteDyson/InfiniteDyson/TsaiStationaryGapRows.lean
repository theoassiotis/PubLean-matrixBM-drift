module

public import InfiniteDyson.TsaiPaddedGapStep
public import InfiniteDyson.TsaiBrownianShift
public import InfiniteDyson.TsaiFreeIteration

/-! Shift covariance of the free row and the forced successor in Tsai,
arXiv:1405.6692v3, Lemma 5.2. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

def TsaiStationaryGapRow (Z : Particles TsaiBrownianSample) : Prop :=
  ∀ k : ℤ, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i t,
    Z i t (tsaiBrownianShift k ω) = Z (i+k) t ω

theorem tsaiStationaryGapRow_free
    {Z : Particles TsaiBrownianSample} {β γ : ℝ} (hβ : 0 ≤ β)
    (hZ : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, Continuous (fun t => Z i t ω) ∧
      (∀ t, 0 < Z i t ω) ∧ ∀ t,
        Z i t ω = γ + (ω (i+1) t - ω i t) +
          β * ∫ r in (0 : ℝ)..(t : ℝ), (Z i r.toNNReal ω)⁻¹) :
    TsaiStationaryGapRow Z := by
  intro k
  have hZ' := (tsaiBrownianShift_measurePreserving k).quasiMeasurePreserving.ae hZ
  filter_upwards [hZ,hZ'] with ω h hz
  intro i t
  let W := fun t : Time => ω (i+k+1) t - ω (i+k) t
  have hEq₁ (T : Time) : Z i T (tsaiBrownianShift k ω) =
      γ + W T + β * ∫ r in (0 : ℝ)..(T : ℝ), (Z i r.toNNReal (tsaiBrownianShift k ω))⁻¹ := by
    simpa only [W, tsaiBrownianShift, show i+1+k = i+k+1 by omega] using (hz i).2.2 T
  have hb := positive_reciprocal_same_driver_order_contraction β γ γ hβ le_rfl W
    (fun t => Z i t (tsaiBrownianShift k ω)) (fun t => Z (i+k) t ω)
    (hz i).1 (h (i+k)).1 (hz i).2.1 (h (i+k)).2.1 hEq₁ (h (i+k)).2.2 t
  linarith only [hb.1,hb.2]

/-- Order of lagged iterates with ordered starts and environments. -/
theorem tsaiPaddedStep_le
    {z w y v : Time → ℤ → ℝ} {ρz ρw β : ℝ} {a b : ℤ → ℝ}
    (hβ : 0 ≤ β) (ha : ∀ j, a j ≤ b j) (hρz : 0 < ρz) (hρw : 0 < ρw)
    (hzD : UniformGapLowerDensity ρz z) (hwD : UniformGapLowerDensity ρw w)
    (hz : ∀ t j, 0 < z t j) (hw : ∀ t j, 0 < w t j)
    (hzc : ∀ j, Continuous (fun t => z t j)) (hwc : ∀ j, Continuous (fun t => w t j))
    (hzw : ∀ t j, z t j ≤ w t j)
    (hyc : ∀ j, Continuous (fun t => y t j)) (hvc : ∀ j, Continuous (fun t => v t j))
    (hy : ∀ t j, 0 < y t j) (hv : ∀ t j, 0 < v t j) (W : ℤ → Time → ℝ)
    (hye : ∀ i, TsaiForcedGapEquation β (a i) (fun t => W (i+1) t-W i t)
      (fun t => y t i) (fun u t => tsaiGapCompression i u (z t)))
    (hve : ∀ i, TsaiForcedGapEquation β (b i) (fun t => W (i+1) t-W i t)
      (fun t => v t i) (fun u t => tsaiGapCompression i u (w t))) :
    ∀ t i, y t i ≤ v t i := by
  intro t i
  have hzK (t : Time) := hzD.summable_tsaiGapCompressionKernel hρz hz hzc i t
  have hwK (t : Time) := hwD.summable_tsaiGapCompressionKernel hρw hw hwc i t
  apply tsai_forcedGap_same_driver_order hβ (ha i) (hyc i) (hvc i)
    (fun t => hy t i) (fun t => hv t i)
    (hzD.continuous_tsaiGapCompression hρz hz hzc (fun t => (hy t i).le) (hyc i) i)
    (hwD.continuous_tsaiGapCompression hρw hw hwc (fun t => (hv t i).le) (hvc i) i)
    (fun t _ hx _ hy h => tsaiGapCompression_monotoneOn
      (fun j => (hz t j).le) (hzK t) hx.le hy.le h)
    (fun t u hu => tsaiGapCompression_antitone_environment
      (hz t) (hzw t) hu.le (hzK t) (hwK t))
    (hye i) (hve i) t

theorem tsaiStationaryGapRow_step
    {Z Y : Particles TsaiBrownianSample} {ρ β γ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hZs : TsaiStationaryGapRow Z)
    (hZ : ∀ᵐ ω ∂tsaiBrownianProduct, UniformGapLowerDensity ρ (fun t j => Z j t ω) ∧
      (∀ t j, 0 < Z j t ω) ∧ (∀ j, Continuous (fun t => Z j t ω)))
    (hY : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => Y i t ω) ∧ (∀ t, 0 < Y i t ω) ∧
        TsaiForcedGapEquation β γ (fun t => ω (i+1) t - ω i t)
          (fun t => Y i t ω) (fun u t => tsaiGapCompression i u (fun j => Z j t ω))) :
    TsaiStationaryGapRow Y := by
  intro k
  have hY' := (tsaiBrownianShift_measurePreserving k).quasiMeasurePreserving.ae hY
  filter_upwards [hZ,hY,hY',hZs k] with ω hz he hs hshift
  intro i t
  let W := fun t : Time => ω (i+k+1) t - ω (i+k) t
  let C := fun u t => tsaiGapCompression (i+k) u (fun j => Z j t ω)
  let X := fun t => Y i t (tsaiBrownianShift k ω)
  let R := fun t => Y (i+k) t ω
  have hCe (u : ℝ) (t : Time) :
      tsaiGapCompression i u (fun j => Z j t (tsaiBrownianShift k ω)) = C u t := by
    simp only [hshift, C]
    exact tsaiGapCompression_shift i k u (fun j => Z j t ω)
  have hX : TsaiForcedGapEquation β γ W X C := by
    simpa only [TsaiForcedGapEquation, W, X, hCe, tsaiBrownianShift,
      show i+1+k = i+k+1 by omega] using (hs i).2.2
  have hR : TsaiForcedGapEquation β γ W R C := (he (i+k)).2.2
  have hCont (z : Time → ℝ) (hzp : ∀ t, 0 < z t) (hzc : Continuous z) :
      Continuous (fun t => C (z t) t) :=
    hz.1.continuous_tsaiGapCompression hρ hz.2.1 hz.2.2 (fun t => (hzp t).le) hzc (i+k)
  have hMono (t : Time) : MonotoneOn (fun u => C u t) (Ioi 0) :=
    (tsaiGapCompression_monotoneOn (fun j => (hz.2.1 t j).le)
      (hz.1.summable_tsaiGapCompressionKernel hρ hz.2.1 hz.2.2 (i+k) t)).mono
        (fun _ h => h.le)
  have hc (t : Time) (y : ℝ) (_ : 0 < y) : C y t ≤ C y t := le_rfl
  exact le_antisymm
    (tsai_forcedGap_same_driver_order hβ le_rfl (hs i).1 (he (i+k)).1
      (hs i).2.1 (he (i+k)).2.1 (hCont X (hs i).2.1 (hs i).1)
      (hCont R (he (i+k)).2.1 (he (i+k)).1) hMono hc hX hR t)
    (tsai_forcedGap_same_driver_order hβ le_rfl (he (i+k)).1 (hs i).1
      (he (i+k)).2.1 (hs i).2.1 (hCont R (he (i+k)).2.1 (he (i+k)).1)
      (hCont X (hs i).2.1 (hs i).1) hMono hc hR hX t)

end
end InfiniteDyson
