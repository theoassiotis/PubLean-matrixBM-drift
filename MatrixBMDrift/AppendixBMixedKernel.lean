module

public import MatrixBMDrift.AppendixBJointDensity

/-! Integral multiplication laws for the actual extended time kernel. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace MatrixBMDrift.AppendixB

/-- The finite inverse-pairing part of the extended kernel. -/
private def kernelCorrection {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (s : Time) (u : ℝ) (t : Time) (v : ℝ) : ℝ :=
  ∑ i, dualColumn D rate x s i u * forwardColumn D.p x t i v

/-- The strict forward propagation in the extended kernel. -/
private def kernelPropagation (D : DiffusionFamily) (s : Time) (u : ℝ) (t : Time) (v : ℝ) : ℝ :=
  if s < t then D.p (t-s) u v else 0

private theorem extendedKernel_eq_correction_sub_propagation {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (s : Time) (u : ℝ) (t : Time) (v : ℝ) :
    conditionedExtendedKernel D rate x s u t v =
      kernelCorrection D rate x s u t v - kernelPropagation D s u t v := by
  unfold conditionedExtendedKernel kernelCorrection kernelPropagation dualColumn
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

private theorem integral_transition_mul_backward {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (i : Fin n)
    (hD : D.IsAdmissibleAt (rate i)) {s t : Time} (hst : s < t)
    {u : ℝ} (hu : u ∈ D.interval) :
    Integrable (fun z => D.p (t-s) u z * backwardColumn D.eigenfunction rate t i z)
      (volume.restrict D.interval) ∧
    (∫ z in D.interval, D.p (t-s) u z * backwardColumn D.eigenfunction rate t i z) =
      backwardColumn D.eigenfunction rate s i u := by
  have hs := hD.scalar_spectral_integral hu (tsub_pos_of_lt hst)
  have he (z : ℝ) : D.p (t-s) u z * backwardColumn D.eigenfunction rate t i z =
      Real.exp (-rate i * (t : ℝ)) * (D.p (t-s) u z * D.eigenfunction (rate i) z) := by
    unfold backwardColumn
    ring
  simp_rw [he]
  refine ⟨hs.1.const_mul _, ?_⟩
  rw [integral_const_mul, hs.2, ← mul_assoc, ← Real.exp_add]
  unfold backwardColumn
  rw [NNReal.coe_sub hst.le]
  ring_nf

private theorem integral_transition_mul_dual {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (i : Fin n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) {s t : Time} (hst : s < t)
    {u : ℝ} (hu : u ∈ D.interval) :
    Integrable (fun z => D.p (t-s) u z * dualColumn D rate x t i z)
      (volume.restrict D.interval) ∧
    (∫ z in D.interval, D.p (t-s) u z * dualColumn D rate x t i z) =
      dualColumn D rate x s i u := by
  let G := initialPairingMatrix D.eigenfunction rate x
  have hb (j : Fin n) := integral_transition_mul_backward D rate j (hD j) hst hu
  have hexpand (z : ℝ) : D.p (t-s) u z * dualColumn D rate x t i z =
      ∑ j, (D.p (t-s) u z * backwardColumn D.eigenfunction rate t j z) * G⁻¹ j i := by
    unfold dualColumn
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by simp [G, mul_assoc])
  have hint (j : Fin n) := (hb j).1.mul_const (G⁻¹ j i)
  simp_rw [hexpand]
  refine ⟨integrable_finsetSum _ (fun j _ => hint j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hint j)]
  simp_rw [integral_mul_const, (hb _).2]
  rfl

private theorem integral_forward_mul_transition {n : ℕ}
    (D : DiffusionFamily) (x : Row n) (i : Fin n)
    (hCK : ChapmanKolmogorovOn D.interval D.p) {s t : Time}
    (hs : 0 < s) (hst : s < t) (hx : x i ∈ D.interval) {v : ℝ} (hv : v ∈ D.interval) :
    Integrable (fun z => forwardColumn D.p x s i z * D.p (t-s) z v)
      (volume.restrict D.interval) ∧
    (∫ z in D.interval, forwardColumn D.p x s i z * D.p (t-s) z v) =
      forwardColumn D.p x t i v := by
  obtain ⟨hi, he⟩ := hCK s (t-s) (x i) v hs (tsub_pos_of_lt hst) hx hv
  rw [add_tsub_cancel_of_le hst.le] at he
  exact ⟨hi, he.symm⟩

private theorem integral_correction_mul_correction {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0) {s a t : Time} (ha : 0 < a) (u v : ℝ) :
    Integrable (fun z => kernelCorrection D rate x s u a z * kernelCorrection D rate x a z t v)
      (volume.restrict D.interval) ∧
    (∫ z in D.interval, kernelCorrection D rate x s u a z * kernelCorrection D rate x a z t v) =
      kernelCorrection D rate x s u t v := by
  classical
  let A := fun i => dualColumn D rate x s i u
  let B := fun j => forwardColumn D.p x t j v
  let F := fun (i j : Fin n) (z : ℝ) => forwardColumn D.p x a i z * dualColumn D rate x a j z
  have he (z : ℝ) :
      kernelCorrection D rate x s u a z * kernelCorrection D rate x a z t v =
        ∑ i, ∑ j, (A i * B j) * F i j z := by
    unfold kernelCorrection
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [A, B, F]
    ring
  have hpair := integral_forward_mul_dual D rate x hD hx hH a ha
  have hint (i j : Fin n) := (hpair i j).1.const_mul (A i * B j)
  have hinner (i : Fin n) := integrable_finsetSum Finset.univ (fun j _ => hint i j)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hinner i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hinner i)]
  have hval (i j : Fin n) :
      (∫ z in D.interval, F i j z) = if i = j then 1 else 0 := (hpair i j).2
  unfold kernelCorrection
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j), Finset.sum_eq_single i]
  · rw [integral_const_mul, hval, ite_eq_left rfl, mul_one]
  · intro j _ hji
    rw [integral_const_mul, hval, ite_eq_right hji.symm, mul_zero]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

private theorem integral_propagation_mul_correction {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : ∀ j, D.IsAdmissibleAt (rate j))
    (s a t : Time) {u v : ℝ} (hu : u ∈ D.interval) :
    Integrable (fun z => kernelPropagation D s u a z * kernelCorrection D rate x a z t v)
      (volume.restrict D.interval) ∧
    (∫ z in D.interval, kernelPropagation D s u a z * kernelCorrection D rate x a z t v) =
      if s < a then kernelCorrection D rate x s u t v else 0 := by
  by_cases hsa : s < a
  · simp only [kernelPropagation, hsa, ite_true]
    have hb (i : Fin n) := integral_transition_mul_dual D rate x i hD hsa hu
    have he (z : ℝ) : D.p (a-s) u z * kernelCorrection D rate x a z t v =
        ∑ i, (D.p (a-s) u z * dualColumn D rate x a i z) * forwardColumn D.p x t i v := by
      simp only [kernelCorrection, Finset.mul_sum, mul_assoc]
    have hi (i : Fin n) := (hb i).1.mul_const (forwardColumn D.p x t i v)
    simp_rw [he]
    refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_mul_const, (hb _).2]
    rfl
  · simp [kernelPropagation, hsa]

private theorem integral_correction_mul_propagation {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hCK : ChapmanKolmogorovOn D.interval D.p)
    (hx : ∀ i, x i ∈ D.interval) (s a t : Time) (ha : 0 < a)
    {u v : ℝ} (hv : v ∈ D.interval) :
    Integrable (fun z => kernelCorrection D rate x s u a z * kernelPropagation D a z t v)
      (volume.restrict D.interval) ∧
    (∫ z in D.interval, kernelCorrection D rate x s u a z * kernelPropagation D a z t v) =
      if a < t then kernelCorrection D rate x s u t v else 0 := by
  by_cases hat : a < t
  · simp only [kernelPropagation, hat, ite_true]
    have hf (i : Fin n) := integral_forward_mul_transition D x i hCK ha hat (hx i) hv
    have he (z : ℝ) : kernelCorrection D rate x s u a z * D.p (t-a) z v =
        ∑ i, dualColumn D rate x s i u * (forwardColumn D.p x a i z * D.p (t-a) z v) := by
      simp only [kernelCorrection, Finset.sum_mul, mul_assoc]
    have hi (i : Fin n) := (hf i).1.const_mul (dualColumn D rate x s i u)
    simp_rw [he]
    refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_const_mul, (hf _).2]
    rfl
  · simp [kernelPropagation, hat]

private theorem integral_propagation_mul_propagation
    (D : DiffusionFamily) (hCK : ChapmanKolmogorovOn D.interval D.p)
    (s a t : Time) {u v : ℝ} (hu : u ∈ D.interval) (hv : v ∈ D.interval) :
    Integrable (fun z => kernelPropagation D s u a z * kernelPropagation D a z t v)
      (volume.restrict D.interval) ∧
    (∫ z in D.interval, kernelPropagation D s u a z * kernelPropagation D a z t v) =
      if s < a ∧ a < t then kernelPropagation D s u t v else 0 := by
  by_cases hsa : s < a <;> by_cases hat : a < t
  · obtain ⟨hi, he⟩ := hCK (a-s) (t-a) u v (tsub_pos_of_lt hsa) (tsub_pos_of_lt hat) hu hv
    have ht : (a-s)+(t-a) = t-s := by
      rw [add_comm, tsub_add_tsub_cancel hat.le hsa.le]
    rw [ht] at he
    simpa only [kernelPropagation, hsa, hat, hsa.trans hat, and_self, ite_true] using ⟨hi, he.symm⟩
  · simp [kernelPropagation, hsa, hat]
  · simp [kernelPropagation, hsa, hat]
  · simp [kernelPropagation, hsa, hat]

/-- The extended kernel's true two-leg integral through an intermediate time.
Its sign is determined by the relative positions of the three times. -/
theorem integral_conditionedExtendedKernel_mul {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0)
    (hCK : ChapmanKolmogorovOn D.interval D.p) (s a t : Time) (ha : 0 < a)
    {u v : ℝ} (hu : u ∈ D.interval) (hv : v ∈ D.interval) :
    Integrable (fun z => conditionedExtendedKernel D rate x s u a z *
        conditionedExtendedKernel D rate x a z t v) (volume.restrict D.interval) ∧
    (∫ z in D.interval, conditionedExtendedKernel D rate x s u a z *
        conditionedExtendedKernel D rate x a z t v) =
      (1 - (if s < a then (1 : ℝ) else 0) - (if a < t then (1 : ℝ) else 0)) *
        conditionedExtendedKernel D rate x s u t v := by
  obtain ⟨hCC, eCC⟩ := integral_correction_mul_correction D rate x hD hx hH ha u v (s:=s) (t:=t)
  obtain ⟨hPC, ePC⟩ := integral_propagation_mul_correction D rate x hD s a t hu (v:=v)
  obtain ⟨hCP, eCP⟩ := integral_correction_mul_propagation D rate x hCK hx s a t ha hv (u:=u)
  obtain ⟨hPP, ePP⟩ := integral_propagation_mul_propagation D hCK s a t hu hv
  have hprod (z : ℝ) :
      (kernelCorrection D rate x s u a z - kernelPropagation D s u a z) *
        (kernelCorrection D rate x a z t v - kernelPropagation D a z t v) =
        kernelCorrection D rate x s u a z * kernelCorrection D rate x a z t v -
        kernelCorrection D rate x s u a z * kernelPropagation D a z t v -
        kernelPropagation D s u a z * kernelCorrection D rate x a z t v +
        kernelPropagation D s u a z * kernelPropagation D a z t v := by ring
  simp_rw [extendedKernel_eq_correction_sub_propagation, hprod]
  refine ⟨((hCC.sub hCP).sub hPC).add hPP, ?_⟩
  have hsum := integral_add ((hCC.sub hCP).sub hPC) hPP
  have hsub := integral_sub (hCC.sub hCP) hPC
  simp only [Pi.sub_apply] at hsum hsub
  rw [hsum, hsub, integral_sub hCC hCP, eCC, eCP, ePC, ePP]
  by_cases hsa : s < a <;> by_cases hat : a < t
  · simp only [hsa, hat, and_self, ite_true]
    ring
  · simp only [hsa, hat, and_false, ite_false, ite_true]
    ring
  · simp only [hsa, hat, false_and, ite_false, ite_true]
    ring
  · have hst : ¬ s < t := not_lt.mpr ((not_lt.mp hat).trans (not_lt.mp hsa))
    simp [kernelPropagation, hsa, hat, hst]

end MatrixBMDrift.AppendixB
