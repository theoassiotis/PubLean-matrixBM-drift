module

public import MatrixBMDrift.Section5BesqArrayRestartGibbs
public import MatrixBMDrift.Section4RegulatorAgreement

/-! Agreement of both native restart regulators with the actual increments
of the supplied wall pushes, on the same original probability space. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open MatrixBougerol.CanonicalItoTimeShift
namespace MatrixBMDrift

/-- A wall regulator is locally constant whenever the position is away
from its wall, including when the wall is absent. -/
private theorem IsWallRegulator.restart_eventually_eq_of_noContact
    {x K : Time → ℝ} {w : Option (Time → ℝ)} (hK : IsWallRegulator x w K)
    (hx : Continuous x) (hw : ∀ b ∈ w, Continuous b) {t : Time}
    (ht : ∀ b ∈ w, x t ≠ b t) : ∀ᶠ s in 𝓝 t, K s = K t := by
  rcases w with _ | b
  · exact Eventually.of_forall fun s => (hK.2.2.2.1 rfl s).trans (hK.2.2.2.1 rfl t).symm
  have hb : b ∈ some b := by simp
  obtain ⟨a,c,htI,hI,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((isClosed_eq hx (hw b hb)).isOpen_compl.mem_nhds (ht b hb))
  filter_upwards [hI] with s hs
  have hts : ∀ r ∈ Icc a c, x r ≠ b r := hsub
  calc
    K s = K a := hK.2.2.2.2 b hb a s hs.1 fun r hr => hts r ⟨hr.1,hr.2.trans hs.2⟩
    _ = K t := (hK.2.2.2.2 b hb a t htI.1 fun r hr => hts r ⟨hr.1,hr.2.trans htI.2⟩).symm

/-- Two contact-supported decompositions of a common signed push agree
when the position is never in contact with both walls at once. -/
private theorem restart_wallRegulators_eq_of_net_eq
    {x L U L' U' : Time → ℝ} {l u : Option (Time → ℝ)} (hx : Continuous x)
    (hl : ∀ b ∈ l, Continuous b) (hu : ∀ b ∈ u, Continuous b)
    (hL : IsWallRegulator x l L) (hU : IsWallRegulator x u U)
    (hL' : IsWallRegulator x l L') (hU' : IsWallRegulator x u U')
    (hsep : ∀ t, (∀ b ∈ l, x t ≠ b t) ∨ (∀ b ∈ u, x t ≠ b t))
    (hnet : ∀ t, L t - U t = L' t - U' t) : L = L' ∧ U = U' := by
  have he (t : Time) : L t - L' t = U t - U' t := by linarith [hnet t]
  have hc : IsLocallyConstant (fun t => L t - L' t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    rcases hsep t with h | h
    · filter_upwards [hL.restart_eventually_eq_of_noContact hx hl h,
        hL'.restart_eventually_eq_of_noContact hx hl h] with s hs hs'
      rw [hs,hs']
    · filter_upwards [hU.restart_eventually_eq_of_noContact hx hu h,
        hU'.restart_eventually_eq_of_noContact hx hu h] with s hs hs'
      rw [he s,he t,hs,hs']
  have hll (t : Time) : L t = L' t := by
    have h := hc.apply_eq_of_preconnectedSpace t 0
    rw [hL.1,hL'.1] at h
    linarith
  exact ⟨funext hll, funext fun t => by linarith [hll t,hnet t]⟩

/-- For two supplied array equations with common positions and drivers,
the actual individual regulator paths agree almost surely at all times. -/
theorem Section5FilteredArrayEquation.regulators_agree_of_positions
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ 𝒢 : Filtration Time mΩ} {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y W L U L' U' : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hX : Section5FilteredArrayEquation P ℱ X W L U a b)
    (hY : Section5FilteredArrayEquation P 𝒢 Y W L' U' a b)
    (hEq : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ t, L t ω = L' t ω ∧ U t ω = U' t ω := by
  have hPosX := hX.geometry
  have hPosY := hY.geometry
  have hAt (j : Particle n) (t : Time) : ∀ᵐ ω ∂P,
      L t ω j.1 j.2 - U t ω j.1 j.2 = L' t ω j.1 j.2 - U' t ω j.1 j.2 := by
    have hSum (m : ℕ) :
        itoSum (fun s ω => Real.sqrt (2*a (Y s ω j.1 j.2))) (fun s ω => W s ω j.1 j.2) t m =ᵐ[P]
        itoSum (fun s ω => Real.sqrt (2*a (X s ω j.1 j.2))) (fun s ω => W s ω j.1 j.2) t m := by
      filter_upwards [hEq] with ω he
      simp only [itoSum,he]
    have h' := TendstoInMeasure.congr_left hSum (hY.sums j t)
    have h := tendstoInMeasure_ae_unique (hX.sums j t) h'
    filter_upwards [h,hEq] with ω ht he
    simp only [← he] at ht
    linarith
  let testTime (q : ℚ) : Time := (q : ℝ).toNNReal
  have hDense : DenseRange testTime := by
    exact (show Function.Surjective Real.toNNReal from fun t => ⟨t,Real.toNNReal_coe⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hCountable := ae_all_iff.mpr (fun j : Particle n =>
    ae_all_iff.mpr fun q : ℚ => hAt j (testTime q))
  filter_upwards [hEq,hPosX,hPosY,hCountable] with ω hω hXω hYω hnet
  have hPush (j : Particle n) :
      (fun t => L t ω j.1 j.2) = (fun t => L' t ω j.1 j.2) ∧
      (fun t => U t ω j.1 j.2) = (fun t => U' t ω j.1 j.2) := by
    let x (t : Time) := X t ω j.1 j.2
    let wall (v : ℕ × ℕ) (t : Time) := arrayAt (X t ω) v.1 v.2
    have hWall {z : Option (ℕ × ℕ)} {f : Time → ℝ} (hf : f ∈ z.map wall) : Continuous f := by
      obtain ⟨v,_,rfl⟩ := Option.mem_map.mp hf
      exact (continuous_arrayAt v.1 v.2).comp hXω.2.1
    obtain ⟨hL,hU⟩ := hXω.2.2 j
    obtain ⟨hL',hU'⟩ := hYω.2.2 j
    have hL' : IsRegulator j (lowerNeighbor j) (fun t => X t ω) (fun t => L' t ω j.1 j.2) := by
      simpa only [hω] using hL'
    have hU' : IsRegulator j (upperNeighbor j) (fun t => X t ω) (fun t => U' t ω j.1 j.2) := by
      simpa only [hω] using hU'
    have hn (t : Time) : L t ω j.1 j.2 - U t ω j.1 j.2 = L' t ω j.1 j.2 - U' t ω j.1 j.2 := by
      have he := Continuous.ext_on hDense (hL.2.1.sub hU.2.1) (hL'.2.1.sub hU'.2.1)
        (Set.forall_mem_range.mpr (hnet j))
      exact congrFun he t
    apply restart_wallRegulators_eq_of_net_eq (x := x)
      (l := (lowerNeighbor j).map wall) (u := (upperNeighbor j).map wall)
      ((continuous_apply j.2).comp ((continuous_apply j.1).comp hXω.2.1))
      (fun _ hf => hWall hf) (fun _ hf => hWall hf) hL hU hL' hU' ?_ hn
    intro t
    by_cases hl : ∀ f ∈ (lowerNeighbor j).map wall, x t ≠ f t
    · exact Or.inl hl
    · push Not at hl
      obtain ⟨f,hf,hx⟩ := hl
      obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hf
      refine Or.inr fun g hg => ?_
      obtain ⟨w,hw,rfl⟩ := Option.mem_map.mp hg
      rw [hx]
      exact (halfArray_lowerNeighbor_lt_upperNeighbor (hXω.1 t) j hv hw).ne
  intro t
  exact ⟨funext fun k => funext fun i => congrFun (hPush ⟨k,i⟩).1 t,
    funext fun k => funext fun i => congrFun (hPush ⟨k,i⟩).2 t⟩


/-- The literal restarted BESQ array, including both original regulator
increments, satisfies its full equation on the original shifted filtration. -/
theorem IsReflectedHalfArray.besq_deterministicRestart_equation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (s : Time) :
    Section5FilteredArrayEquation P
      (shiftedFiltration (halfArrayDriverFiltration W (X 0) hRef.2.1 hRef.2.2.1) s)
      (besqArrayRestartPath X s) (besqArrayRestartDriver W s)
      (besqArrayRestartPush L s) (besqArrayRestartPush U s) (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)) := by
  let ν := δ/2-1
  let rate : Row n := fun i => μ.val i/2
  let parameter := gibbsParameterExtension rate
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hdim : 2*(ν+1)=δ := by dsimp [ν]; ring
  have hparam : gibbsRatePrefix parameter n=rate := gibbsRatePrefix_parameterExtension rate
  have hr (i : Fin n) : 0 ≤ parameter i.val := by
    change 0 ≤ gibbsRatePrefix parameter n i
    rw [hparam]
    exact div_nonneg (μ.property.1 i) (by norm_num)
  apply hRef.filteredArrayEquation.deterministicRestart
    ((continuous_const.mul (continuous_const.mul continuous_id)).sqrt)
  intro k
  have hh := section5Restart_wideBesq_levelDrift_continuous hν parameter hr k
  simpa only [hdim,hparam] using hh

/-- Any native strong reference with the literal restarted drivers and
all-time matching positions has both pushes equal to the actual increments. -/
theorem IsReflectedHalfArray.besq_deterministicRestart_regulators_agree
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U Y LP UP : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (s : Time)
    (hY : IsReflectedHalfArray P Y (besqArrayRestartDriver W s) LP UP (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (hPos : ∀ᵐ ω ∂P, ∀ t, Y t ω=X (s+t) ω) :
    ∀ᵐ ω ∂P, ∀ t,
      LP t ω=L (s+t) ω-L s ω ∧ UP t ω=U (s+t) ω-U s ω := by
  exact hY.filteredArrayEquation.regulators_agree_of_positions
    (hRef.besq_deterministicRestart_equation δ hδ μ s) hPos

/-- Full same-original-space deterministic restart: positions and BOTH
native regulators agree with the actual supplied elapsed paths and push
increments, under only the original Gibbs initialization. -/
theorem IsReflectedHalfArray.besq_deterministicRestart_of_initialGibbs_with_regulators
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ=0)
    (hInitial : P.map (X 0)=gibbsLaw hn (fun z => 2*z) (fun _ => δ)
      (besselPhi (δ/2-1)) (fun i => μ.val i/2) M) (s : Time) :
    ∃ Y LP UP : Time → Ω → HalfArray n,
      Y 0=X s ∧
      IsReflectedHalfArray P Y (besqArrayRestartDriver W s) LP UP (fun z => 2*z)
        (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω=X (s+t) ω ∧
        LP t ω=L (s+t) ω-L s ω ∧ UP t ω=U (s+t) ω-U s ω) := by
  obtain ⟨Y,LP,UP,hY0,hYRef,hPos⟩ :=
    hRef.besq_deterministicRestart_of_initialGibbs hn δ hδ μ hμ M hM hInitial s
  refine ⟨Y,LP,UP,hY0,hYRef,?_⟩
  filter_upwards [hPos,hRef.besq_deterministicRestart_regulators_agree δ hδ μ s hYRef hPos]
    with ω hp hk t
  exact ⟨hp t,hk t⟩

end MatrixBMDrift
