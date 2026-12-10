module

public import MatrixBMDrift.GibbsReferenceDisintegration
public import MatrixBMDrift.Section4BesqUniqueness
public import MatrixBMDrift.Section4GeneralStrongUniqueness
public import Mathlib.Topology.LocallyConstant.Basic

/-! Contact determines each regulator from the positions and the signed push. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace MatrixBMDrift

/-- A wall regulator is locally constant whenever the position is away
from its wall, including when the wall is absent. -/
private theorem IsWallRegulator.eventually_eq_of_noContact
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
private theorem wallRegulators_eq_of_net_eq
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
    · filter_upwards [hL.eventually_eq_of_noContact hx hl h,
        hL'.eventually_eq_of_noContact hx hl h] with s hs hs'
      rw [hs,hs']
    · filter_upwards [hU.eventually_eq_of_noContact hx hu h,
        hU'.eventually_eq_of_noContact hx hu h] with s hs hs'
      rw [he s,he t,hs,hs']
  have hll (t : Time) : L t = L' t := by
    have h := hc.apply_eq_of_preconnectedSpace t 0
    rw [hL.1,hL'.1] at h
    linarith
  exact ⟨funext hll, funext fun t => by linarith [hll t,hnet t]⟩

/-- Both present walls belong to distinct ordered coordinates of the
same lower row. -/
theorem halfArray_lowerNeighbor_lt_upperNeighbor {n : ℕ} {x : HalfArray n}
    (hx : InHalfArray x) (j : Particle n) {l u : ℕ × ℕ}
    (hl : l ∈ lowerNeighbor j) (hu : u ∈ upperNeighbor j) :
    arrayAt x l.1 l.2 < arrayAt x u.1 u.2 := by
  rcases j with ⟨⟨k,hk⟩,⟨i,hi⟩⟩
  change i < (k+2)/2 at hi
  have hrow : k - 1 < 2 * n - 1 := by omega
  have hwidth : rowWidth (⟨k - 1,hrow⟩ : Level n) = (k - 1 + 2)/2 := rfl
  have hlt {p q : ℕ} (hpq : p < q) (hq : q < (k - 1 + 2)/2) :
      arrayAt x (k-1) p < arrayAt x (k-1) q := by
    have hqp : q < rowWidth (⟨k-1,hrow⟩ : Level n) := hwidth ▸ hq
    have hpp := hpq.trans hqp
    simp only [arrayAt, dite_eq_left hrow, dite_eq_left hpp, dite_eq_left hqp]
    exact (hx.1 ⟨k-1,hrow⟩).2 hpq
  by_cases hk0 : k = 0
  · simp [lowerNeighbor,hk0] at hl
  by_cases hodd : k % 2 = 1
  · have hL : (k-1,i) = l := by simpa [lowerNeighbor,hk0,hodd] using hl
    have hU : i < k/2 ∧ (k-1,i+1) = u := by simpa [upperNeighbor,hk0,hodd,rowWidth] using hu
    rw [← hL,← hU.2]
    have := hU.1
    exact hlt (by omega) (by omega)
  · by_cases hi0 : i = 0
    · simp [lowerNeighbor,hk0,hodd,hi0] at hl
    have hL : (k-1,i-1) = l := by simpa [lowerNeighbor,hk0,hodd,hi0] using hl
    have hU : i < k/2 ∧ (k-1,i) = u := by simpa [upperNeighbor,hk0,hodd,rowWidth] using hu
    rw [← hL,← hU.2]
    have := hU.1
    exact hlt (by omega) (by omega)

/-- For two supplied array equations with common positions and drivers,
the actual individual regulator paths agree almost surely at all times. -/
theorem IsReflectedHalfArray.regulators_agree_of_positions
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X Y W L U L' U' : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hX : IsReflectedHalfArray P X W L U a b) (hY : IsReflectedHalfArray P Y W L' U' a b)
    (hEq : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ t, L t ω = L' t ω ∧ U t ω = U' t ω := by
  have hPosX := hX.2.2.2.2.2.2.2.1
  have hPosY := hY.2.2.2.2.2.2.2.1
  have hAt (j : Particle n) (t : Time) : ∀ᵐ ω ∂P,
      L t ω j.1 j.2 - U t ω j.1 j.2 = L' t ω j.1 j.2 - U' t ω j.1 j.2 := by
    have hSum (m : ℕ) :
        itoSum (fun s ω => Real.sqrt (2*a (Y s ω j.1 j.2))) (fun s ω => W s ω j.1 j.2) t m =ᵐ[P]
        itoSum (fun s ω => Real.sqrt (2*a (X s ω j.1 j.2))) (fun s ω => W s ω j.1 j.2) t m := by
      filter_upwards [hEq] with ω he
      simp only [itoSum,he]
    have h' := TendstoInMeasure.congr_left hSum (hY.2.2.2.2.2.2.2.2 j t)
    have h := tendstoInMeasure_ae_unique (hX.2.2.2.2.2.2.2.2 j t) h'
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
    apply wallRegulators_eq_of_net_eq (x := x)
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

/-- The full pathwise uniqueness consequence for wide BESQ includes
the two individual contact regulator paths. -/
theorem wideBesq_supplied_array_pathwise_unique_with_regulators
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {ν : ℝ} (hν : 0 ≤ ν) (parameter : ℕ → ℝ)
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    {P : Measure Ω} {X Y W L U L' U' : Time → Ω → HalfArray n}
    (hX : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (hY : IsReflectedHalfArray P Y W L' U' (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (hStart : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω ∧ L t ω = L' t ω ∧ U t ω = U' t ω := by
  have h := wideBesq_supplied_array_pathwise_unique hn hν parameter hr0 hX hY hStart
  filter_upwards [h,hX.regulators_agree_of_positions hY h] with ω hp hk t
  exact ⟨hp t,hk t⟩

/-- General same-basis uniqueness also determines both individual wall pushes. -/
theorem section4General_supplied_array_pathwise_unique_with_regulators
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (parameter : ℕ → ℝ) (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n,
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    {P : Measure Ω} {X Y W L U L' U' : Time → Ω → HalfArray n}
    (hX : IsReflectedHalfArray P X W L U D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (hY : IsReflectedHalfArray P Y W L' U' D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (hStart : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω ∧ L t ω = L' t ω ∧ U t ω = U' t ω := by
  have h := section4General_supplied_array_pathwise_unique hn D hI hcoef parameter hr0 hrD hYW hX hY hStart
  filter_upwards [h,hX.regulators_agree_of_positions hY h] with ω hp hk t
  exact ⟨hp t,hk t⟩

end MatrixBMDrift
