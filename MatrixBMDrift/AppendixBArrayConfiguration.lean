module

public import MatrixBMDrift.AppendixBArrayEntrance
public import InfiniteDyson.FiniteGridFactorialMeasure





@[expose] public section
noncomputable section
open MeasureTheory InfiniteDyson Set
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

/-- Finite configurations of genuinely variable row widths. -/
def dependentGridConfigurationPath (J : Finset ℝ) (width : J → ℕ)
    (y : (t : J) → Fin (width t) → ℝ) : ℝ → Configuration :=
  extendJointConfiguration J (fun t => Configuration.ofTuple (y t))

@[simp] theorem dependentGridConfigurationPath_at (J : Finset ℝ) (width : J → ℕ)
    (y : (t : J) → Fin (width t) → ℝ) (t : J) :
    dependentGridConfigurationPath J width y t = Configuration.ofTuple (y t) := by
  simp only [dependentGridConfigurationPath, extendJointConfiguration, dite_eq_left t.property]

 
def dependentGridAtomsEquiv (J : Finset ℝ) (width : J → ℕ)
    (y : (t : J) → Fin (width t) → ℝ) :
    (Σ t : J, Fin (width t)) ≃ SpaceTimeAtoms J (dependentGridConfigurationPath J width y) where
  toFun p :=
    let a := tupleLabelledAtomsEquiv (y p.1) p.2
    ⟨((p.1, a.val.1), a.val.2), by
      simpa only [dependentGridConfigurationPath_at] using a.property⟩
  invFun a :=
    ⟨a.val.1.1, (tupleLabelledAtomsEquiv (y a.val.1.1)).symm
      ⟨(a.val.1.2, a.val.2), by
        simpa only [dependentGridConfigurationPath_at] using a.property⟩⟩
  left_inv p := by
    rcases p with ⟨t,i⟩
    change (⟨t, (tupleLabelledAtomsEquiv (y t)).symm (tupleLabelledAtomsEquiv (y t) i)⟩ :
      Σ t : J, Fin (width t)) = ⟨t,i⟩
    rw [Equiv.symm_apply_apply]
  right_inv a := by
    have h := (tupleLabelledAtomsEquiv (y a.val.1.1)).apply_symm_apply
      (⟨(a.val.1.2, a.val.2), by simpa only [dependentGridConfigurationPath_at] using a.property⟩ :
        (Configuration.ofTuple (y a.val.1.1)).LabelledAtoms)
    apply Subtype.ext
    change ((a.val.1.1, _), _) = a.val
    have hpos := congrArg (fun b : (Configuration.ofTuple (y a.val.1.1)).LabelledAtoms => b.val.1) h
    have hmult := congrArg (fun b : (Configuration.ofTuple (y a.val.1.1)).LabelledAtoms => b.val.2) h
    exact Prod.ext (Prod.ext rfl hpos) hmult

theorem dependentGridAtomsEquiv_visible (J : Finset ℝ) (width : J → ℕ)
    (y : (t : J) → Fin (width t) → ℝ) (p : Σ t : J, Fin (width t)) :
    (dependentGridAtomsEquiv J width y p).val.1 = (p.1, y p.1 p.2) := by
  exact Prod.ext rfl (tupleLabelledAtomsEquiv_position (y p.1) p.2)



theorem factorialCount_dependentGrid_eq_sum (J : Finset ℝ) (width : J → ℕ)
    (y : (t : J) → Fin (width t) → ℝ) (l : ℕ) (A : Set (Fin l → J × ℝ)) :
    factorialCount J (dependentGridConfigurationPath J width y) l A =
      ∑ e : Fin l ↪ (Σ t : J, Fin (width t)),
        if (fun i => ((e i).1, y (e i).1 (e i).2)) ∈ A then 1 else 0 := by
  let E := (Equiv.refl (Fin l)).embeddingCongr (dependentGridAtomsEquiv J width y)
  unfold factorialCount
  rw [← E.tsum_eq (fun e : Fin l ↪ SpaceTimeAtoms J (dependentGridConfigurationPath J width y) =>
    if (fun i => (e i).val.1) ∈ A then (1 : ℝ≥0∞) else 0), tsum_fintype]
  apply Finset.sum_congr rfl
  intro e _
  have hv : (fun i => ((E e) i).val.1) = fun i => ((e i).1, y (e i).1 (e i).2) := by
    funext i
    exact dependentGridAtomsEquiv_visible J width y (e i)
  rw [hv]

/-- Exact finite Dirac-sum identity for the unchanged upstream factorial measure. -/
theorem factorialCountingMeasure_dependentGrid_eq_sum (J : Finset ℝ) (width : J → ℕ)
    (y : (t : J) → Fin (width t) → ℝ) (l : ℕ) :
    factorialCountingMeasure J (dependentGridConfigurationPath J width y) l =
      ∑ e : Fin l ↪ (Σ t : J, Fin (width t)),
        Measure.dirac (fun i => ((e i).1, y (e i).1 (e i).2)) := by
  ext A hA
  rw [factorialCountingMeasure_apply J _ l hA, factorialCount_dependentGrid_eq_sum,
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]

/-- Measurability of the actual configuration map with dependent widths. -/
theorem measurable_dependentGridConfigurationPath (J : Finset ℝ) (width : J → ℕ) :
    Measurable (dependentGridConfigurationPath J width) := by
  apply measurable_pi_iff.mpr
  intro r
  by_cases hr : r ∈ J
  · simp only [dependentGridConfigurationPath, extendJointConfiguration, dite_eq_left hr]
    exact (Configuration.continuous_ofTuple (width ⟨r,hr⟩)).measurable.comp (measurable_pi_apply (⟨r,hr⟩ : J))
  · simp only [dependentGridConfigurationPath, extendJointConfiguration, dite_eq_right hr]
    exact measurable_const

/-- Expected factorial measures of arbitrary variable-width random arrays are
literal sums of their actual labelled marginal laws. -/
theorem expectedFactorialMeasure_dependentGrid_eq_sum (J : Finset ℝ) (width : J → ℕ)
    (P : Measure ((t : J) → Fin (width t) → ℝ)) (l : ℕ) :
    expectedFactorialMeasure (P.map (dependentGridConfigurationPath J width)) J l =
      ∑ e : Fin l ↪ (Σ t : J, Fin (width t)),
        P.map (fun y i => ((e i).1, y (e i).1 (e i).2)) := by
  ext A hA
  rw [expectedFactorialMeasure_apply _ _ _ hA,
    lintegral_map (measurable_factorialCount J l hA) (measurable_dependentGridConfigurationPath J width)]
  simp_rw [factorialCount_dependentGrid_eq_sum]
  have he (e : Fin l ↪ (Σ t : J, Fin (width t))) :
      Measurable (fun y : (t : J) → Fin (width t) → ℝ =>
        fun i => ((e i).1, y (e i).1 (e i).2)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.prodMk ((measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1))
  rw [lintegral_finsetSum _ (fun e _ => measurable_const.ite (hA.preimage (he e)) measurable_const),
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Measure.map_apply (he e) hA, ← lintegral_indicator_one (hA.preimage (he e))]
  rfl


/-- Reindex the actual alternating array by any exact finite set of real level
marks. This changes only labels, retaining every row's literal width. -/
def arrayReindex {n : ℕ} {J : Finset ℝ} (τ : Level n ≃ J) :
    HalfArray n ≃ᵐ ((t : J) → Fin (rowWidth (τ.symm t)) → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun k : Level n => Row (rowWidth k)) τ.symm).symm

@[simp] theorem arrayReindex_apply {n : ℕ} {J : Finset ℝ} (τ : Level n ≃ J)
    (x : HalfArray n) (t : J) : arrayReindex τ x t=x (τ.symm t) := rfl

/-- Actual point-configuration law of a variable-width alternating array. -/
def arrayConfigurationLaw {n : ℕ} (P : Measure (HalfArray n))
    {J : Finset ℝ} (τ : Level n ≃ J) : ConfigurationLaw :=
  (P.map (arrayReindex τ)).map
    (dependentGridConfigurationPath J (fun t => rowWidth (τ.symm t)))



theorem expectedFactorialMeasure_array_eq_sum {n : ℕ} (P : Measure (HalfArray n))
    {J : Finset ℝ} (τ : Level n ≃ J) (l : ℕ) :
    expectedFactorialMeasure (arrayConfigurationLaw P τ) J l =
      ∑ e : Fin l ↪ (Σ t : J, Fin (rowWidth (τ.symm t))),
        P.map (fun x i => ((e i).1, x (τ.symm (e i).1) (e i).2)) := by
  rw [arrayConfigurationLaw,expectedFactorialMeasure_dependentGrid_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  have he : Measurable (fun y : (t : J) → Fin (rowWidth (τ.symm t)) → ℝ =>
      fun i : Fin l => ((e i).1,y (e i).1 (e i).2)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.prodMk ((measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1))
  rw [Measure.map_map he (arrayReindex τ).measurable]
  rfl

/-- Number of genuine scalar particle slots, counting every level. -/
def arrayParticleCount (n : ℕ) : ℕ := ∑ k : Level n, rowWidth k


/-- The half-array contains exactly n² real particles; virtual boundary rows
contribute no particle slots. -/
theorem arrayParticleCount_eq_sq (n : ℕ) : arrayParticleCount n=n^2 := by
  have hs (m : ℕ) : (∑ i ∈ Finset.range (2*m+1), (i+2)/2)=(m+1)^2 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        show (2*m+1+2)/2=m+1 by omega,show (2*m+1+1+2)/2=m+2 by omega]
      ring
  cases n with
  | zero => simp [arrayParticleCount,Level]
  | succ m =>
    change (∑ k : Fin (2*(m+1)-1), (k.val+2)/2)=(m+1)^2
    rw [show 2*(m+1)-1=2*m+1 by omega]
    exact (Fin.sum_univ_eq_sum_range (fun k => (k+2)/2) _).trans (hs m)

/-- Actual factorial mass: each ordered injective particle selection contributes
once. No artificial extra factors come from the virtual boundary rows. -/
theorem expectedFactorialMeasure_array_univ {n : ℕ} (P : Measure (HalfArray n))
    [IsProbabilityMeasure P] {J : Finset ℝ} (τ : Level n ≃ J) (l : ℕ) :
    expectedFactorialMeasure (arrayConfigurationLaw P τ) J l Set.univ =
      ((arrayParticleCount n).descFactorial l : ℝ≥0∞) := by
  rw [expectedFactorialMeasure_array_eq_sum,Measure.finsetSum_apply]
  have he (e : Fin l ↪ (Σ t : J, Fin (rowWidth (τ.symm t)))) :
      Measurable (fun x : HalfArray n => fun i : Fin l =>
        ((e i).1,x (τ.symm (e i).1) (e i).2)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.prodMk ((measurable_pi_apply (e i).2).comp (measurable_pi_apply (τ.symm (e i).1)))
  simp only [Measure.map_apply (he _) MeasurableSet.univ,Set.preimage_univ,measure_univ,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hs : (∑ t : J,rowWidth (τ.symm t))=arrayParticleCount n := by
    exact Equiv.sum_comp τ.symm (fun k : Level n => rowWidth k)
  rw [hs]

/-- The literal real level labels 0,1,...,2n-2. -/
def arrayLevelMarks (n : ℕ) : Finset ℝ :=
  Finset.univ.image (fun k : Level n => (k.val : ℝ))

def arrayLevelMarksEquiv (n : ℕ) : Level n ≃ arrayLevelMarks n :=
  Equiv.ofBijective (fun k=>⟨(k.val : ℝ),Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩) (by
    constructor
    · intro k j h
      apply Fin.ext
      exact Nat.cast_injective (congrArg Subtype.val h)
    · intro t
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp t.property
      exact ⟨k,Subtype.ext hk⟩)

/-- Concrete positive-time entrance-array configuration law, with the exact
zero-based level marks and the upstream factorial-measure carrier. -/
def zeroEntranceArrayConfigurationLaw {n : ℕ} (hn : 0<n) (δ : ℝ)
    (μ : ClosedChamber n) (t : Time) : ConfigurationLaw :=
  arrayConfigurationLaw (zeroEntranceArrayLaw hn δ μ t) (arrayLevelMarksEquiv n)

theorem zeroEntranceArray_expectedFactorial_univ {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) (l : ℕ) :
    expectedFactorialMeasure (zeroEntranceArrayConfigurationLaw hn δ μ t)
      (arrayLevelMarks n) l univ = ((arrayParticleCount n).descFactorial l : ℝ≥0∞) := by
  have := (zeroEntranceArrayLaw_probability_and_top hn δ hδ μ hμ t ht).1
  exact expectedFactorialMeasure_array_univ _ _ l

end MatrixBMDrift.AppendixB
