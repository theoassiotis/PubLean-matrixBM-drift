module

public import InfiniteDyson.TsaiStationaryIterationDensity
public import InfiniteDyson.TsaiStationaryGapDensityLimit
public import InfiniteDyson.TsaiFreeIterationMoments
public import InfiniteDyson.TsaiPaddedGapLimit

/-! Construction of all constant-start iterates on the canonical
Brownian product, Tsai arXiv:1405.6692v3, (2.8) and Lemmas 5.2–5.4. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

private abbrev CanonicalRow := Particles TsaiBrownianSample
private abbrev driver := CountableBrownianBasis.coordinate
private abbrev canonicalF := CountableBrownianBasis.jointFiltration

private theorem canonicalB : BrownianFamily tsaiBrownianProduct canonicalF driver :=
  scalarWienerLaw_countableBrownianFamily

private structure CanonicalPositiveDensityRow (γ : ℝ) (Z : CanonicalRow) : Prop where
  adapted : ∀ i, StronglyAdapted canonicalF (Z i)
  stationary : TsaiStationaryGapRow Z
  path : ∀ᵐ ω ∂tsaiBrownianProduct, UniformGapLowerDensity γ (fun t i => Z i t ω) ∧
    (∀ t i, 0 < Z i t ω) ∧ ∀ i, Continuous (fun t => Z i t ω)

private def CanonicalRowOrder (X Y : CanonicalRow) : Prop :=
  ∀ᵐ ω ∂tsaiBrownianProduct, ∀ t i, X i t ω ≤ Y i t ω

private def CanonicalFree (β γ : ℝ) (Z : CanonicalRow) : Prop :=
  ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, TsaiForcedGapEquation β γ
    (fun t => driver (i+1) t ω-driver i t ω) (fun t => Z i t ω) (fun _ _ => 0)

private def CanonicalStep (β γ : ℝ) (Z Y : CanonicalRow) : Prop :=
  ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, TsaiForcedGapEquation β γ
    (fun t => driver (i+1) t ω-driver i t ω) (fun t => Y i t ω)
    (fun u t => tsaiGapCompression i u (fun j => Z j t ω))

private structure CanonicalIterationStage (β γ : ℝ) (start : CanonicalRow) where
  previous : CanonicalRow
  current : CanonicalRow
  previous_good : CanonicalPositiveDensityRow γ previous
  current_good : CanonicalPositiveDensityRow γ current
  previous_order : CanonicalRowOrder current previous
  start_order : CanonicalRowOrder current start
  equation : CanonicalFree β γ current ∨ CanonicalStep β γ previous current

private theorem exists_canonicalIterationStage_next
    (β γ : ℝ) (hβ : 1 ≤ β) (hγ : 0 < γ) {start : CanonicalRow}
    (cap : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ≤ T, ∀ m, m ≠ 0 → gapAverage (fun i => start i t ω) 1 m ≤ M)
    (hInt : ∀ t : Time, (∫⁻ ω, ENNReal.ofReal (start 0 t ω) ∂tsaiBrownianProduct) ≠ ∞)
    (old : CanonicalIterationStage β γ start) :
    ∃ new : CanonicalIterationStage β γ start,
      new.previous = old.current ∧ CanonicalStep β γ old.current new.current := by
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  obtain ⟨Y,hYa,hY⟩ := exists_tsai_paddedGapStep canonicalB β hβ (fun _ => γ) (fun _ => hγ)
    γ hγ old.current_good.adapted (old.current_good.path.mono fun _ h => ⟨h.2.2,h.2.1,h.1⟩)
  have hYorder : CanonicalRowOrder Y old.current := by
    rcases old.equation with hfree | hforced
    · filter_upwards [hY,hfree,old.current_good.path] with ω hy he hz
      intro t i
      have comp := tsai_forcedGap_le_free_on hβ0 (a:=γ) (b:=γ) le_rfl (T:=t)
        (W:=fun s => driver (i+1) s ω-driver i s ω)
        (X := fun t => Y i t ω) (Q := fun t => old.current i t ω)
        (C := fun u t => tsaiGapCompression i u (fun j => old.current j t ω))
        (hy i).1.continuousOn (hz.2.2 i).continuousOn
        (fun s _ => (hy i).2.1 s) (fun s _ => hz.2.1 s i)
        (hz.1.continuous_tsaiGapCompression hγ hz.2.1 hz.2.2
          (fun t => ((hy i).2.1 t).le) (hy i).1 i).continuousOn
        (fun s _ => tsaiGapCompression_nonneg (fun j => (hz.2.1 s j).le) ((hy i).2.1 s).le i)
        (fun s _ => (hy i).2.2 s)
        (fun s _ => by simpa only [sub_zero] using he i s)
      exact comp t le_rfl
    · filter_upwards [hY,hforced,old.previous_good.path,old.current_good.path,
        old.previous_order] with ω hy he hp hz ho
      exact tsaiPaddedStep_le hβ0 (fun _ => le_rfl) hγ hγ hz.1 hp.1 hz.2.1 hp.2.1
        hz.2.2 hp.2.2 ho (fun i => (hy i).1) hz.2.2
        (fun t i => (hy i).2.1 t) hz.2.1 (fun i t => driver i t ω)
        (fun i => (hy i).2.2) he
  have hS : TsaiStationaryGapRow Y := tsaiStationaryGapRow_step hβ0 hγ
    old.current_good.stationary old.current_good.path hY
  have hYstart : CanonicalRowOrder Y start := by
    filter_upwards [hYorder,old.start_order] with ω ho hs
    exact fun t i => (ho t i).trans (hs t i)
  have hYfin (t : Time) : (∫⁻ ω, ENNReal.ofReal (Y 0 t ω) ∂tsaiBrownianProduct) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr (hInt t))
    exact hYstart.mono fun ω h => ENNReal.ofReal_le_ofReal (h t 0)
  have hcap (T : Time) : ∀ᵐ ω ∂tsaiBrownianProduct, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ≤ T, ∀ m, m ≠ 0 → gapAverage (fun j => old.current j t ω) 1 m ≤ M := by
    filter_upwards [cap,old.start_order] with ω hc hs
    obtain ⟨M,hM,hm⟩ := hc T
    exact ⟨M,hM,fun t ht m hm0 => (gapAverage_one_mono (hs t) m).trans (hm t ht m hm0)⟩
  have hFixed (T : Time) :=
    ae_tsaiFixedGapLowerDensity_of_stationary_step hβ0 hγ old.current_good.adapted hYa
      old.current_good.stationary hS old.current_good.path hY hYorder T (hcap T) (hYfin T)
  have hYpath : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => Y i t ω) ∧ (∀ t, 0 < Y i t ω) ∧
      Continuous (fun t => tsaiGapCompression i (Y i t ω) (fun j => old.current j t ω)) ∧
      (∀ t, 0 ≤ tsaiGapCompression i (Y i t ω) (fun j => old.current j t ω)) ∧
      TsaiForcedGapEquation β γ (fun t => driver (i+1) t ω-driver i t ω)
        (fun t => Y i t ω) (fun u t => tsaiGapCompression i u (fun j => old.current j t ω)) := by
    filter_upwards [hY,old.current_good.path] with ω hy hz
    intro i
    refine ⟨(hy i).1,(hy i).2.1,?_,?_,(hy i).2.2⟩
    · exact hz.1.continuous_tsaiGapCompression hγ hz.2.1 hz.2.2
        (fun t => ((hy i).2.1 t).le) (hy i).1 i
    · exact fun t => tsaiGapCompression_nonneg (fun j => (hz.2.1 t j).le) ((hy i).2.1 t).le i
  have hD : ∀ᵐ ω ∂tsaiBrownianProduct, UniformGapLowerDensity γ (fun t i => Y i t ω) :=
    ae_uniformGapLowerDensity_of_fixed_density_bessel_controls canonicalB hβ (fun t i => Y i t) hFixed
      (ae_tsaiForcedGapEquation_elapsed_bessel_control hβ0
        (a := fun _ => γ) (C := fun i ω u t => tsaiGapCompression i u (fun j => old.current j t ω)) hYpath)
  have hGood : CanonicalPositiveDensityRow γ Y := ⟨hYa,hS,by
    filter_upwards [hD,hY] with ω hD he
    exact ⟨hD,fun t i => (he i).2.1 t,fun i => (he i).1⟩⟩
  have hEq : CanonicalStep β γ old.current Y := hY.mono fun ω hy i => (hy i).2.2
  exact ⟨⟨old.current,Y,old.current_good,hGood,hYorder,hYstart,Or.inr hEq⟩,rfl,hEq⟩

theorem tsaiStationaryGapRow_iInf (Z : ℕ → Particles TsaiBrownianSample)
    (hZ : ∀ n, TsaiStationaryGapRow (Z n)) :
    TsaiStationaryGapRow (fun i t ω => ⨅ n, Z n i t ω) := by
  intro k
  filter_upwards [ae_all_iff.mpr (fun n => hZ n k)] with ω h
  intro i t
  simp only [h]

/-- The canonical constant-start stationary iteration is constructed with
uniform lower density at every finite stage and at the pointwise infimum. -/
theorem exists_tsai_canonicalGapIterates (β γ : ℝ) (hβ : 1 ≤ β) (hγ : 0 < γ) :
    ∃ Z : ℕ → Particles TsaiBrownianSample,
      (∀ n i, StronglyAdapted CountableBrownianBasis.jointFiltration (Z n i)) ∧
      (∀ n, TsaiStationaryGapRow (Z n)) ∧
      (∀ᵐ ω ∂tsaiBrownianProduct,
        TsaiGapIterates β (fun _ => γ) (fun i t => ω (i+1) t - ω i t)
          (fun n i t => Z n i t ω) ∧
        (∀ n, UniformGapLowerDensity γ (fun t i => Z n i t ω)) ∧
        UniformGapLowerDensity γ (fun t i => ⨅ n, Z n i t ω)) := by
  classical
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  obtain ⟨Z0,hZ0a,hZ0⟩ := exists_free_tsaiGapIterate canonicalB β hβ γ hγ (fun _ => γ)
    (fun _ => le_rfl)
  have hZ0f : CanonicalFree β γ Z0 := by
    filter_upwards [hZ0] with ω h
    intro i T
    simpa only [sub_zero] using (h.2 i).2.2 T
  have hZ0g : CanonicalPositiveDensityRow γ Z0 := ⟨hZ0a,
    tsaiStationaryGapRow_free hβ0 (hZ0.mono fun _ h => h.2), by
      filter_upwards [hZ0] with ω h
      exact ⟨h.1,fun t i => (h.2 i).2.1 t,fun i => (h.2 i).1⟩⟩
  have hfree : ∀ᵐ ω ∂tsaiBrownianProduct,
      (∀ i, Continuous (fun t => Z0 i t ω)) ∧ (∀ i t, 0 < Z0 i t ω) ∧
        ∀ i, TsaiForcedGapEquation β γ
          (fun t => driver (i+1) t ω-driver i t ω) (fun t => Z0 i t ω) (fun _ _ => 0) := by
    filter_upwards [hZ0,hZ0f] with ω h hf
    exact ⟨fun i => (h.2 i).1,fun i t => (h.2 i).2.1 t,hf⟩
  have hCap := canonicalB.ae_uniform_freeGap_firstMoment_const hβ γ hfree
  have hFin (T : Time) := canonicalB.lintegral_ofReal_freeGap_ne_top hβ hfree 0 T
  let initial : CanonicalIterationStage β γ Z0 :=
    ⟨Z0,Z0,hZ0g,hZ0g,Eventually.of_forall fun _ _ _ => le_rfl,
      Eventually.of_forall fun _ _ _ => le_rfl,Or.inl hZ0f⟩
  let next (old : CanonicalIterationStage β γ Z0) :=
    Classical.choose (exists_canonicalIterationStage_next β γ hβ hγ hCap hFin old)
  let rows : ℕ → CanonicalIterationStage β γ Z0 := fun n => (next^[n]) initial
  let Z (n : ℕ) := (rows n).current
  have rows_succ (n : ℕ) : rows (n+1) = next (rows n) := by
    simp only [rows, Function.iterate_succ_apply']
  have hStep (n : ℕ) : CanonicalStep β γ (Z n) (Z (n+1)) := by
    change CanonicalStep β γ (rows n).current (rows (n+1)).current
    rw [rows_succ]
    exact (Classical.choose_spec (exists_canonicalIterationStage_next β γ hβ hγ hCap hFin (rows n))).2
  have hZp (n : ℕ) := (rows n).current_good.path
  have hZad (n : ℕ) := (rows n).current_good.adapted
  have hZstat (n : ℕ) := (rows n).current_good.stationary
  have hArray : ∀ᵐ ω ∂tsaiBrownianProduct,
        TsaiGapIterates β (fun _ => γ) (fun i t => ω (i+1) t - ω i t)
          (fun n i t => Z n i t ω) ∧
        ∀ n, UniformGapLowerDensity γ (fun t i => Z n i t ω) := by
    filter_upwards [ae_all_iff.mpr hZp, ae_all_iff.mpr hStep, hZ0f] with ω hp hs hf
    exact ⟨⟨fun n i => (hp n).2.2 i,fun n i t => (hp n).2.1 t i,hf,hs⟩,fun n => (hp n).1⟩
  let C (n : ℕ) (i : ℤ) (ω : TsaiBrownianSample) (u : ℝ) (t : Time) :=
    match n with
    | 0 => 0
    | k+1 => tsaiGapCompression i u (fun j => Z k j t ω)
  have hFull (n : ℕ) : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => Z n i t ω) ∧ (∀ t,0<Z n i t ω) ∧
      Continuous (fun t => C n i ω (Z n i t ω) t) ∧ (∀ t,0≤C n i ω (Z n i t ω) t) ∧
      TsaiForcedGapEquation β γ (fun t => driver (i+1) t ω-driver i t ω)
        (fun t => Z n i t ω) (C n i ω) := by
    filter_upwards [hArray] with ω ⟨hA,hD⟩
    intro i
    refine ⟨hA.continuous n i,hA.positive n i,?_⟩
    cases n with
    | zero => exact ⟨continuous_const,fun _ => le_rfl,hA.free i⟩
    | succ n =>
      refine ⟨?_,?_,hA.step n i⟩
      · exact (hD n).continuous_tsaiGapCompression hγ (fun t j => hA.positive n j t)
          (hA.continuous n) (fun t => (hA.positive (n+1) i t).le) (hA.continuous (n+1) i) i
      · exact fun t => tsaiGapCompression_nonneg (fun j => (hA.positive n j t).le)
          (hA.positive (n+1) i t).le i
  have hLower := ae_uniformGapLowerDensity_stationary_forced_iterate_iInf canonicalB hβ
    (q := Z) (a := fun _ _ => γ) (C := C)
    (fun n i t => ((hZad n i t).mono (canonicalF.le t)).measurable)
    (hArray.mono fun ω h i t => h.1.antitone hβ0 hγ h.2 i t)
    (fun k => ae_all_iff.mpr (fun n => hZstat n k)) hFin
    (fun n t => (hZp n).mono fun ω h ε hε => by
      obtain ⟨M,hM⟩ := h.1 t ε hε
      exact ⟨M,fun m hm hm0 => hM m hm hm0 t le_rfl⟩) hFull
  exact ⟨Z,hZad,hZstat,by
    filter_upwards [hArray,hLower] with ω h hl
    exact ⟨h.1,h.2,hl⟩⟩

end
end InfiniteDyson
