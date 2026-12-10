module

public import InfiniteDyson.TsaiStationaryGapRows
public import InfiniteDyson.TsaiPaddedGapLimit
public import InfiniteDyson.TsaiCanonicalGapIterates

/-! Tsai, arXiv:1405.6692v3, Lemma 5.5: decreasing adapted iterates on
an arbitrary supplied Brownian space. Canonical rows are pulled back only
for pathwise comparison. Each new row is constructed on the original
filtration, which is never changed. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped NNReal Topology
namespace InfiniteDyson

private structure TsaiTransportRow {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (γ : ℝ)
    (R : ℕ → Particles Ω) (n : ℕ) where
  value : Particles Ω
  adapted : ∀ i, StronglyAdapted F (value i)
  paths : ∀ᵐ ω ∂P, (∀ i, Continuous (fun t => value i t ω)) ∧
    (∀ t i, 0<value i t ω) ∧ UniformGapLowerDensity γ (fun t i => value i t ω)
  dominates : ∀ᵐ ω ∂P, ∀ i t, R n i t ω≤value i t ω

/-- Adapted decreasing iterates can be constructed on the supplied space
above any supplied positive lower-density reference array on the same
driver. The reference itself need not be adapted or measurable. -/
theorem exists_adapted_tsaiGapIterates_dominating_reference
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β γ : ℝ} (hβ : 1≤β) (hγ : 0<γ) (a : ℤ → ℝ) (ha : ∀ i,γ≤a i)
    (R : ℕ → Particles Ω)
    (hR : ∀ᵐ ω ∂P,
      TsaiGapIterates β (fun _ => γ) (fun i t => B (i+1) t ω-B i t ω)
        (fun n i t => R n i t ω) ∧
      ∀ n,UniformGapLowerDensity γ (fun t i => R n i t ω)) :
    ∃ Q : ℕ → Particles Ω, (∀ n i,StronglyAdapted F (Q n i)) ∧
      ∀ᵐ ω ∂P,
        TsaiGapIterates β a (fun i t => B (i+1) t ω-B i t ω)
          (fun n i t => Q n i t ω) ∧
        (∀ n,UniformGapLowerDensity γ (fun t i => Q n i t ω)) ∧
        (∀ i t,Antitone (fun n => Q n i t ω)) ∧
        ∀ n i t,R n i t ω≤Q n i t ω := by
  classical
  have hβ0 : 0≤β := by linarith
  have hbase : ∃ r : TsaiTransportRow P F γ R 0,
      ∀ᵐ ω ∂P, ∀ i,TsaiForcedGapEquation β (a i)
        (fun t => B (i+1) t ω-B i t ω) (fun t => r.value i t ω) (fun _ _ => 0) := by
    obtain ⟨Z,hZa,hZ⟩ := exists_free_tsaiGapIterate hB β hβ γ hγ a ha
    have hd : ∀ᵐ ω ∂P, ∀ i t,R 0 i t ω≤Z i t ω := by
      filter_upwards [hR,hZ] with ω hr hz
      intro i t
      have he : ∀ t,R 0 i t ω = γ+(B (i+1) t ω-B i t ω)+
          β*∫ r in (0:ℝ)..(t:ℝ),(R 0 i r.toNNReal ω)⁻¹ := by
        simpa only [TsaiForcedGapEquation,sub_zero] using hr.1.free i
      exact sub_nonneg.mp (positive_reciprocal_same_driver_order_contraction β γ (a i) hβ0 (ha i)
        (fun t => B (i+1) t ω-B i t ω) (fun t => R 0 i t ω) (fun t => Z i t ω)
        (hr.1.continuous 0 i) (hz.2 i).1 (hr.1.positive 0 i) (hz.2 i).2.1 he
        (hz.2 i).2.2 t).1
    let r : TsaiTransportRow P F γ R 0 := ⟨Z,hZa,hZ.mono (fun ω hz =>
      ⟨fun i => (hz.2 i).1,fun t i => (hz.2 i).2.1 t,hz.1⟩),hd⟩
    refine ⟨r,?_⟩
    filter_upwards [hZ] with ω hz
    intro i t
    simpa only [r,TsaiForcedGapEquation,sub_zero] using (hz.2 i).2.2 t
  have hnext (n : ℕ) (r : TsaiTransportRow P F γ R n) :
      ∃ s : TsaiTransportRow P F γ R (n+1), ∀ᵐ ω ∂P, ∀ i,
        TsaiForcedGapEquation β (a i) (fun t => B (i+1) t ω-B i t ω)
          (fun t => s.value i t ω)
          (fun y t => tsaiGapCompression i y (fun j => r.value j t ω)) := by
    obtain ⟨Y,hYa,hY⟩ := exists_tsai_paddedGapStep hB β hβ a
      (fun i => hγ.trans_le (ha i)) γ hγ r.adapted r.paths
    have hd : ∀ᵐ ω ∂P, ∀ i t,R (n+1) i t ω≤Y i t ω := by
      filter_upwards [hR,r.paths,r.dominates,hY] with ω hr hz hdom hy
      have hh := tsaiPaddedStep_le hβ0 ha hγ hγ (hr.2 n) hz.2.2
        (fun t i => hr.1.positive n i t) hz.2.1 (hr.1.continuous n) hz.1
        (fun t i => hdom i t) (hr.1.continuous (n+1)) (fun i => (hy i).1)
        (fun t i => hr.1.positive (n+1) i t) (fun t i => (hy i).2.1 t)
        (fun i t => B i t ω) (hr.1.step n) (fun i => (hy i).2.2)
      exact fun i t => hh t i
    have hyPaths : ∀ᵐ ω ∂P, (∀ i,Continuous (fun t => Y i t ω)) ∧
        (∀ t i,0<Y i t ω) ∧ UniformGapLowerDensity γ (fun t i => Y i t ω) := by
      filter_upwards [hY,hR,hd] with ω hy hr hd
      exact ⟨fun i => (hy i).1,fun t i => (hy i).2.1 t,
        (hr.2 (n+1)).mono (fun t i => hd i t)⟩
    let s : TsaiTransportRow P F γ R (n+1) := ⟨Y,hYa,hyPaths,hd⟩
    refine ⟨s,?_⟩
    exact hY.mono (fun ω hy i => (hy i).2.2)
  let base := Classical.choose hbase
  let next (n : ℕ) (r : TsaiTransportRow P F γ R n) := Classical.choose (hnext n r)
  let rows : (n : ℕ) → TsaiTransportRow P F γ R n := Nat.rec base (fun n r => next n r)
  let Q : ℕ → Particles Ω := fun n => (rows n).value
  have hfree : ∀ᵐ ω ∂P, ∀ i,TsaiForcedGapEquation β (a i)
      (fun t => B (i+1) t ω-B i t ω) (fun t => Q 0 i t ω) (fun _ _ => 0) :=
    Classical.choose_spec hbase
  have hstep (n : ℕ) : ∀ᵐ ω ∂P, ∀ i,
      TsaiForcedGapEquation β (a i) (fun t => B (i+1) t ω-B i t ω)
        (fun t => Q (n+1) i t ω) (fun y t => tsaiGapCompression i y (fun j => Q n j t ω)) :=
    Classical.choose_spec (hnext n (rows n))
  refine ⟨Q,fun n => (rows n).adapted,?_⟩
  filter_upwards [ae_all_iff.mpr (fun n => (rows n).paths),hfree,ae_all_iff.mpr hstep,
    ae_all_iff.mpr (fun n => (rows n).dominates)] with ω hp hf hs hd
  have hIter : TsaiGapIterates β a (fun i t => B (i+1) t ω-B i t ω)
      (fun n i t => Q n i t ω) :=
    ⟨fun n i => (hp n).1 i,fun n i t => (hp n).2.1 t i,hf,hs⟩
  exact ⟨hIter,fun n => (hp n).2.2,hIter.antitone hβ0 hγ (fun n => (hp n).2.2),hd⟩

/-- Pull the canonical reference to the supplied Brownian space and
construct the adapted rows there. The positive lower density passes to
the literal infimum by comparison with the canonical limiting field. -/
theorem exists_adapted_tsaiGapIterates_of_canonical_reference_dominates
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β γ : ℝ} (hβ : 1≤β) (hγ : 0<γ) (a : ℤ → ℝ) (ha : ∀ i,γ≤a i)
    (R : ℕ → Particles TsaiBrownianSample)
    (hR : ∀ᵐ ω ∂tsaiBrownianProduct,
      TsaiGapIterates β (fun _ => γ) (fun i t => ω (i+1) t-ω i t)
        (fun n i t => R n i t ω) ∧
      (∀ n,UniformGapLowerDensity γ (fun t i => R n i t ω)) ∧
      UniformGapLowerDensity γ (fun t i => ⨅ n,R n i t ω)) :
    ∃ Q : ℕ → Particles Ω, (∀ n i,StronglyAdapted F (Q n i)) ∧
      (∀ᵐ ω ∂P,
        TsaiGapIterates β a (fun i t => B (i+1) t ω-B i t ω)
          (fun n i t => Q n i t ω) ∧
        (∀ n,UniformGapLowerDensity γ (fun t i => Q n i t ω)) ∧
        (∀ i t,Antitone (fun n => Q n i t ω)) ∧
        UniformGapLowerDensity γ (fun t i => ⨅ n,Q n i t ω) ∧
        (∀ i t,0≤⨅ n,Q n i t ω) ∧
        ∀ i,(⨅ n,Q n i 0 ω)=a i) ∧
      ∃ U : Ω → TsaiBrownianSample, MeasurePreserving U P tsaiBrownianProduct ∧
        ∀ᵐ ω ∂P,∀ t i,(⨅ n,R n i t (U ω))≤⨅ n,Q n i t ω := by
  obtain ⟨U,hU,hUeq⟩ := hB.exists_tsaiBrownianSample
  let R' : ℕ → Particles Ω := fun n i t ω => R n i t (U ω)
  have hRef : ∀ᵐ ω ∂P,
      TsaiGapIterates β (fun _ => γ) (fun i t => B (i+1) t ω-B i t ω)
        (fun n i t => R' n i t ω) ∧
      (∀ n,UniformGapLowerDensity γ (fun t i => R' n i t ω)) ∧
      UniformGapLowerDensity γ (fun t i => ⨅ n,R' n i t ω) := by
    filter_upwards [hU.quasiMeasurePreserving.ae hR,hUeq] with ω hr hu
    have he : (fun i t => U ω (i+1) t-U ω i t) =
        (fun i t => B (i+1) t ω-B i t ω) := by
      funext i t
      rw [hu (i+1) t,hu i t]
    rw [he] at hr
    exact hr
  obtain ⟨Q,hQa,hQ⟩ := exists_adapted_tsaiGapIterates_dominating_reference hB hβ hγ a ha R'
    (hRef.mono fun ω h => ⟨h.1,h.2.1⟩)
  have hDomInf : ∀ᵐ ω ∂P,∀ t i,(⨅ n,R n i t (U ω))≤⨅ n,Q n i t ω := by
    filter_upwards [hQ,hRef] with ω hq hr
    intro t i
    apply le_csInf (Set.range_nonempty _)
    rintro y ⟨n,rfl⟩
    have hbelow : BddBelow (Set.range (fun k => R' k i t ω)) :=
      ⟨0,by rintro y ⟨k,rfl⟩; exact (hr.1.positive k i t).le⟩
    exact (ciInf_le hbelow n).trans (hq.2.2.2 n i t)
  refine ⟨Q,hQa,?_,U,hU,hDomInf⟩
  have hBzero : ∀ᵐ ω ∂P,∀ i,B i 0 ω=0 :=
    ae_all_iff.mpr fun i => (hB.1 i).1.eval_zero_ae_eq_zero
  filter_upwards [hQ,hRef,hBzero] with ω hq hr hb
  have hInfLe (t : Time) (i : ℤ) : (⨅ n,R' n i t ω)≤⨅ n,Q n i t ω := by
    apply le_csInf (Set.range_nonempty _)
    rintro y ⟨n,rfl⟩
    have hbelow : BddBelow (Set.range (fun k => R' k i t ω)) :=
      ⟨0,by rintro y ⟨k,rfl⟩; exact (hr.1.positive k i t).le⟩
    exact (ciInf_le hbelow n).trans (hq.2.2.2 n i t)
  have hNonneg (i : ℤ) (t : Time) : 0≤⨅ n,Q n i t ω := by
    apply le_csInf (Set.range_nonempty _)
    rintro y ⟨n,rfl⟩
    exact (hq.1.positive n i t).le
  have hstart (n : ℕ) (i : ℤ) : Q n i 0 ω=a i := by
    cases n with
    | zero =>
      have he := hq.1.free i 0
      simpa only [NNReal.coe_zero,intervalIntegral.integral_same,mul_zero,hb,
        sub_self,add_zero] using he
    | succ n =>
      have he := hq.1.step n i 0
      simpa only [NNReal.coe_zero,intervalIntegral.integral_same,mul_zero,hb,
        sub_self,add_zero] using he
  refine ⟨hq.1,hq.2.1,hq.2.2.1,hr.2.2.mono hInfLe,hNonneg,?_⟩
  intro i
  simp_rw [hstart]
  simp

/-- Projection of the reference-dominance construction, retaining the
original adaptation and all lower-density and initial-value conclusions. -/
theorem exists_adapted_tsaiGapIterates_of_canonical_reference
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β γ : ℝ} (hβ : 1≤β) (hγ : 0<γ) (a : ℤ → ℝ) (ha : ∀ i,γ≤a i)
    (R : ℕ → Particles TsaiBrownianSample)
    (hR : ∀ᵐ ω ∂tsaiBrownianProduct,
      TsaiGapIterates β (fun _ => γ) (fun i t => ω (i+1) t-ω i t)
        (fun n i t => R n i t ω) ∧
      (∀ n,UniformGapLowerDensity γ (fun t i => R n i t ω)) ∧
      UniformGapLowerDensity γ (fun t i => ⨅ n,R n i t ω)) :
    ∃ Q : ℕ → Particles Ω, (∀ n i,StronglyAdapted F (Q n i)) ∧
      ∀ᵐ ω ∂P,
        TsaiGapIterates β a (fun i t => B (i+1) t ω-B i t ω)
          (fun n i t => Q n i t ω) ∧
        (∀ n,UniformGapLowerDensity γ (fun t i => Q n i t ω)) ∧
        (∀ i t,Antitone (fun n => Q n i t ω)) ∧
        UniformGapLowerDensity γ (fun t i => ⨅ n,Q n i t ω) ∧
        (∀ i t,0≤⨅ n,Q n i t ω) ∧
        ∀ i,(⨅ n,Q n i 0 ω)=a i := by
  obtain ⟨Q,hQa,hQ,_⟩ := exists_adapted_tsaiGapIterates_of_canonical_reference_dominates
    hB hβ hγ a ha R hR
  exact ⟨Q,hQa,hQ⟩

/-- Tsai's arbitrary-start decreasing iteration on the exact originally
supplied Brownian probability space and filtration. The canonical
constant-start construction discharges the reference-existence input. -/
theorem exists_adapted_tsaiGapIterates
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β γ : ℝ} (hβ : 1≤β) (hγ : 0<γ) (a : ℤ → ℝ) (ha : ∀ i,γ≤a i) :
    ∃ Q : ℕ → Particles Ω, (∀ n i,StronglyAdapted F (Q n i)) ∧
      ∀ᵐ ω ∂P,
        TsaiGapIterates β a (fun i t => B (i+1) t ω-B i t ω)
          (fun n i t => Q n i t ω) ∧
        (∀ n,UniformGapLowerDensity γ (fun t i => Q n i t ω)) ∧
        (∀ i t,Antitone (fun n => Q n i t ω)) ∧
        UniformGapLowerDensity γ (fun t i => ⨅ n,Q n i t ω) ∧
        (∀ i t,0≤⨅ n,Q n i t ω) ∧
        ∀ i,(⨅ n,Q n i 0 ω)=a i := by
  obtain ⟨R,_,_,hR⟩ := exists_tsai_canonicalGapIterates β γ hβ hγ
  exact exists_adapted_tsaiGapIterates_of_canonical_reference hB hβ hγ a ha R hR

end InfiniteDyson
