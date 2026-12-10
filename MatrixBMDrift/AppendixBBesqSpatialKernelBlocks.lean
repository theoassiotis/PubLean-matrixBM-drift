module

public import MatrixBMDrift.AppendixBBesqSpatialKernel
public import MatrixBMDrift.AppendixBVirtualFactorizationBesqProduct

/-! The full determinant of the concrete extended kernel is proportional
to the literal product-of-determinants BESQ Gibbs density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Matrix
open scoped BigOperators Classical

namespace MatrixBMDrift.AppendixB

/-- Sampling the actual normalized extended kernel at any physical slots
gives the literal rectangular correction, in any fixed source enumeration. -/
theorem virtualExtendedKernel_sample_eq_matrix
    {τ X ι q : Type*} [Fintype ι] [Fintype q] [DecidableEq q] {n : ℕ}
    (e : q ≃ Fin n) (rawB F : τ → Fin n → X → ℝ)
    (P : τ → τ → X → X → ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (a : ι → τ) (u : ι → X) :
    (Matrix.of fun i j => virtualExtendedKernel (virtualBiorthogonalColumn rawB G)
      F P (a i) (a j) (u i) (u j)) =
      (Matrix.of fun i k => rawB (a i) (e k) (u i)) *
        (G.submatrix e e)⁻¹ *
        (Matrix.of fun k j => F (a j) (e k) (u j)) -
        Matrix.of (fun i j => P (a i) (a j) (u i) (u j)) := by
  let B : Matrix ι (Fin n) ℝ := Matrix.of fun i k => rawB (a i) k (u i)
  let A : Matrix (Fin n) ι ℝ := Matrix.of fun k j => F (a j) k (u j)
  let T : Matrix ι ι ℝ := Matrix.of fun i j => P (a i) (a j) (u i) (u j)
  have h : (Matrix.of fun i j => virtualExtendedKernel (virtualBiorthogonalColumn rawB G)
      F P (a i) (a j) (u i) (u j)) = B * G⁻¹ * A - T := by
    ext i j
    change virtualExtendedKernel (virtualBiorthogonalColumn rawB G) F P
      (a i) (a j) (u i) (u j) = (B * G⁻¹ * A - T) i j
    rw [virtualExtendedKernel_biorthogonal_eq_sum]
    simp only [B,A,T,Matrix.sub_apply,Matrix.of_apply,Matrix.mul_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h]
  change _ = B.submatrix id e * (G.submatrix e e)⁻¹ * A.submatrix e id - T
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

/-- The half-array level as the natural index of the spatial kernel. -/
def besqSpatialLevel {j : ℕ} (a : Level (j+1)) : Fin (2*j+1) :=
  ⟨a.val,by have := a.isLt; omega⟩

/-- Extend the paper's rates μ/2 in the exact Gibbs row bookkeeping. -/
def besqSpatialActualRate {n : ℕ} (μ : ClosedChamber n) : ℕ → ℝ :=
  gibbsParameter (fun i => μ.val i/2)

theorem besqSpatialActualRate_nonneg {n : ℕ} (μ : ClosedChamber n) :
    ∀ i, 0 ≤ besqSpatialActualRate μ i :=
  besqSpatialGibbsParameter_nonneg _ fun i => div_nonneg (μ.property.1 i) (by norm_num)

theorem besqSpatialActualRate_strict {j : ℕ} (μ : ClosedChamber (j+1))
    (hμ : StrictMono μ.val) (a b : ℕ) (hab : a < b) (hb : b ≤ j) :
    besqSpatialActualRate μ a < besqSpatialActualRate μ b :=
  besqSpatialGibbsParameter_strict _ (hμ.div_const (by norm_num)) a b hab hb

private theorem arrayAt_top_readout {n : ℕ} (hn : 0 < n) (x : HalfArray n) (i : Fin n) :
    arrayAt x (2*(n-1)) i.val = topRow hn x i := by
  have hki : 2*(n-1) < 2*n-1 := by omega
  have ht : ⟨2*(n-1),hki⟩ = topLevel hn := by apply Fin.ext; simp [topLevel]; omega
  have hi : i.val < rowWidth (⟨2*(n-1),hki⟩ : Level n) := by rw [ht,rowWidth_top]; exact i.isLt
  rw [arrayAt, dite_eq_left hki, dite_eq_left hi]
  revert hi
  rw [ht]
  intro hi
  rfl

/-- The model-specific full-size determinant agrees up to a fixed scalar
with the actual ordered BESQ array density. Every real link, virtual birth
and terminal test has its literal value. -/
theorem besqSpatial_full_det_proportional (j : ℕ)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) :
    ∃ c : ℝ, ∀ x : HalfArray (j+1), ArrayRowsPositive x → ArrayAdjacentSeparated x →
      (Matrix.of fun a b : Particle (j+1) =>
        besqSpatialKernel (δ/2-1) (besqSpatialActualRate μ) j t
          (besqSpatialLevel a.1) (x a.1 a.2) (besqSpatialLevel b.1) (x b.1 b.2)).det =
      c * zeroEntranceArrayDeterminantalDensity (by omega : 0 < j+1) δ μ t x := by
  let ν := δ/2-1
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  let r := besqSpatialActualRate μ
  have hr := besqSpatialActualRate_nonneg μ
  have hStr := besqSpatialActualRate_strict μ hμ
  let hn : 0 < j+1 := by omega
  let b := virtualHalfArrayBirth (j+1)
  let w := virtualHalfArrayWidth (j+1)
  let e := virtualHalfArraySourceEquiv hn
  let f := virtualHalfArraySlotEquiv hn
  let clock (a : Fin (2*((j+1)-1)+1)) : Fin (2*j+1) :=
    ⟨a.val,by have := a.isLt; omega⟩
  let G := besqArrayTerminalPairing ν r j t
  let Gv := G.submatrix e e
  have hG : Gv.det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact (besqArrayTerminalPairing_pos hν r j (fun k _ => hr k) hStr t ht).2.ne'
  let c₀ := virtualLiteralMultiplier (virtualHalfArray_balance_zero (j+1))
    (virtualHalfArray_balance_step (j+1)) (virtualHalfArrayBirthTerminal hn) Gv
  let c := c₀ / zeroEntranceArrayConstant δ μ.val t
  refine ⟨c, ?_⟩
  intro x hpos hsep
  let u (a : VirtualSlot w) := x (f a).1 (f a).2
  let av (a : VirtualSlot w) := clock a.1
  have huv (a : VirtualSlot w) : 0 < u a := (hpos (f a).1).1 (f a).2
  have hRead (a : VirtualSlot w) : u a = arrayAt x a.1.val a.2.val :=
    virtualHalfArraySlotEquiv_readout hn x a
  have hBirthLevel (s : VirtualSource b) : besqSpatialBirth (e s) = clock s.1 := by
    apply Fin.ext
    change 2*(e s).val = s.1.val
    symm
    simpa only [e, Equiv.symm_apply_apply] using virtualHalfArraySourceEquiv_symm_level hn (e s)
  have hLevel (a : VirtualSlot w) : besqSpatialLevel (f a).1 = av a := by
    rcases a with ⟨a,i⟩
    apply Fin.ext
    rfl
  let A : Matrix (VirtualSource b) (VirtualSlot w) ℝ := Matrix.of fun s a =>
    besqSpatialSignedForward ν r j (av a) (e s) (u a)
  let B : Matrix (VirtualSlot w) (VirtualSource b) ℝ := Matrix.of fun a s =>
    besqSpatialSignedBackward ν r j t (av a) (e s) (u a)
  let T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ := Matrix.of fun a z =>
    besqSpatialSignedPropagation ν r j (av a) (av z) (u a) (u z)
  let eW k := besqArrayEqualWeight ν (r k) (r (k+1))
  let gW k := besqArrayUnequalWeight ν (r (k+1))
  let F : Matrix (Fin (j+1)) (Fin (j+1)) ℝ := Matrix.of fun i k =>
    besqArrayTerminalScalar ν (r j) t i.val (topRow hn x k)
  have hLaws := besqSpatialKernel_productLaws hν r hr j hStr t ht
  have hAC (s : VirtualSource b) (a : VirtualSlot w) (ha : a.1 < s.1) : A s a = 0 := by
    exact hLaws.forward_zero (av a) (e s)
      (by rw [hBirthLevel s]; exact not_le.mpr ha) (u a)
  have hTC (a z : VirtualSlot w) (ha : z.1 ≤ a.1) : T a z = 0 :=
    hLaws.causal (av a) (av z) (not_lt.mpr ha) (u a) (u z)
  have hBirth (a : Fin (2*((j+1)-1)+1)) (i : Fin (b a)) (k : Fin (w a)) :
      A ⟨a,i⟩ ⟨a,k⟩ = 1 := by
    change besqSpatialSignedForward ν r j (clock a) (e ⟨a,i⟩) (u ⟨a,k⟩) = 1
    rw [← hBirthLevel (⟨a,i⟩ : VirtualSource b)]
    exact besqSpatialSignedForward_at_birth ν r j _ (huv ⟨a,k⟩)
  have hTerm (i k : Fin (j+1)) :
      B ⟨Fin.last _, virtualHalfArrayBirthTerminal hn (e.symm i)⟩ (e.symm k) = F k i := by
    let q : VirtualSlot w := ⟨Fin.last _,virtualHalfArrayBirthTerminal hn (e.symm i)⟩
    have hLast : av q = Fin.last (2*j) := by apply Fin.ext; simp [av, clock, q]
    have hU : u q = topRow hn x i := by
      rw [hRead q]
      simp only [q, Fin.val_last, e, virtualHalfArrayBirthTerminal_symm_val]
      exact arrayAt_top_readout hn x i
    change besqSpatialSignedBackward ν r j t (av q) (e (e.symm k)) (u q) = F k i
    rw [hLast, e.apply_symm_apply, besqSpatialSignedBackward_at_terminal ν r j t k (huv q), hU]
    rfl
  have hSample : (Matrix.of fun a z : Particle (j+1) =>
       besqSpatialKernel ν r j t (besqSpatialLevel a.1) (x a.1 a.2)
        (besqSpatialLevel z.1) (x z.1 z.2)).submatrix f f =
      B*Gv⁻¹*A-T := by
    rw [← virtualExtendedKernel_sample_eq_matrix e (besqSpatialSignedBackward ν r j t)
      (besqSpatialSignedForward ν r j) (besqSpatialSignedPropagation ν r j) G av u]
    ext a z
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hLevel]
    rfl
  have hSquare : (Matrix.of fun a z : Particle (j+1) =>
       besqSpatialKernel ν r j t (besqSpatialLevel a.1) (x a.1 a.2)
        (besqSpatialLevel z.1) (x z.1 z.2)).det = (B*Gv⁻¹*A-T).det := by
    rw [← hSample, Matrix.det_submatrix_equiv_self]
  rw [hSquare]
  have hProduct := virtualHalfArray_full_det_product hn x Gv hG A B T eW gW F
    hAC hTC hBirth ?_ ?_ hTerm
  · rw [hProduct]
    have hCoef := zeroEntranceArrayConstant_pos δ hδ μ.val hμ t
    have hδeq : 2*(ν+1) = δ := by dsimp [ν]; ring
    have hθ : r j = μ.val ⟨j, by omega⟩/2 := by
      simp [r, besqSpatialActualRate, gibbsParameter]
    have hF : F.det = zeroEntranceArrayTerminal hn δ μ.val t x := by
      rw [zeroEntranceArrayTerminal_eq_terminalScalar]
      congr 1
      ext a z
      simp only [F, Matrix.of_apply, hθ, Nat.add_sub_cancel, ν]
    rw [hF]
    unfold zeroEntranceArrayDeterminantalDensity
    rw [← Fin.prod_univ_eq_prod_range]
    have hLayer (k : Fin ((j+1)-1)) :
        (arrayWeightedEqualMatrix (eW k.val) (arrayOddRow x k.val) (arrayEvenRow x k.val)).det *
        (arrayWeightedUnequalMatrix (gW k.val) (arrayEvenRow x k.val) (arrayOddRow x (k.val+1))).det =
        arrayLayerDeterminant (fun u=>2*u) (fun _=>δ)
          (besselPhi (δ/2-1)) (gibbsParameter (fun i=>μ.val i/2)) x k.val := by
      unfold eW gW besqArrayEqualWeight besqArrayUnequalWeight arrayLayerDeterminant
      rw [hδeq]
      rfl
    simp_rw [hLayer]
    change c₀ * _ = c * _
    dsimp only [c]
    field_simp [hCoef.ne']
  · intro k i l
    have hk : k.val+1 < j+1 := by omega
    let a := virtualHalfArrayEqualPre k.val hk
    let p : VirtualSlot w := ⟨a.castSucc,(finCongr (virtualHalfArray_equal_widths k.val hk).1).symm i⟩
    let q : VirtualSlot w := ⟨a.succ,(finCongr (virtualHalfArray_equal_widths k.val hk).2.1).symm l⟩
    let a₀ : Fin (2*j) := ⟨2*k.val,by omega⟩
    have h1 : av p = a₀.castSucc := Fin.ext rfl
    have h2 : av q = a₀.succ := Fin.ext rfl
    have h3 : u p = arrayOddRow x k.val i := (hRead p).trans (by rfl)
    have h4 : u q = arrayEvenRow x k.val l := (hRead q).trans (by rfl)
    change besqSpatialSignedPropagation ν r j (av p) (av q) (u p) (u q) = _
    rw [h1,h2,besqSpatialSignedPropagation_adjacent hν r hr j a₀ (huv p) (huv q),h3,h4]
    have hm : a₀.val%2=0 := by dsimp [a₀]; omega
    have hd : a₀.val/2=k.val := by dsimp [a₀]; omega
    rw [hm, hd, ite_eq_left rfl]
  · intro k i l
    have hk : k.val+1 < j+1 := by omega
    let a := virtualHalfArrayUnequalPre k.val hk
    let p : VirtualSlot w := ⟨a.castSucc,(finCongr (virtualHalfArray_unequal_widths k.val hk).1).symm i⟩
    let q : VirtualSlot w := ⟨a.succ,(finCongr (virtualHalfArray_unequal_widths k.val hk).2.1).symm l⟩
    let a₀ : Fin (2*j) := ⟨2*k.val+1,by omega⟩
    have h1 : av p = a₀.castSucc := Fin.ext rfl
    have h2 : av q = a₀.succ := Fin.ext rfl
    have h3 : u p = arrayEvenRow x k.val i := (hRead p).trans (by rfl)
    have h4 : u q = arrayOddRow x (k.val+1) l := (hRead q).trans (by
      unfold q a arrayOddRow virtualHalfArrayUnequalPre
      simp only [Fin.val_succ]
      congr 1)
    change besqSpatialSignedPropagation ν r j (av p) (av q) (u p) (u q) = _
    rw [h1,h2,besqSpatialSignedPropagation_adjacent hν r hr j a₀ (huv p) (huv q),h3,h4]
    have hm : a₀.val%2≠0 := by dsimp [a₀]; omega
    have hd : a₀.val/2=k.val := by dsimp [a₀]; omega
    rw [ite_eq_right hm, hd]
    have hne := (hsep k.val k.isLt).2 i l
    by_cases hlt : arrayEvenRow x k.val i < arrayOddRow x (k.val+1) l
    · simp [hlt, hlt.le, gW]
    · have hle : ¬ arrayEvenRow x k.val i ≤ arrayOddRow x (k.val+1) l :=
        fun h => hlt (lt_of_le_of_ne h hne)
      simp [hlt, hle]

end MatrixBMDrift.AppendixB
