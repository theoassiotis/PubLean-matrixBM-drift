module

public import MatrixBMDrift.GeneralSpatialKernel

/-! A terminal-independent full determinant shape for the alternating
half-array. This isolates the algebra from all diffusion-specific analysis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Matrix
open scoped BigOperators Classical
namespace MatrixBMDrift.AppendixB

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

/-- The actual extended kernel has the literal terminal determinant and
physical equal/unequal determinant product, up to one fixed scalar. -/
theorem generalSpatial_full_det_product (j : ℕ) (weights : ℕ → ℝ → ℝ)
    (hm : ∀ k, Measurable (weights k)) (hc : ∀ k, ContinuousOn (weights k) (Ioi (0:ℝ)))
    (hw : ∀ k x, 0 < x → 0 < weights k x) (hlocal : GeneralSpatialLocalProducts weights j)
    (g : Fin (j+1) → ℝ → ℝ) (hg : ∀ k, Measurable (g k))
    (hterminal : GeneralSpatialTerminalProducts weights g)
    (hMoment : (generalSpatialPairing weights j g).det ≠ 0)
    (eW gW : ℕ → ℝ → ℝ)
    (hEven : ∀ k x, 0 < x → weights (2*k) x = eW k x)
    (hOdd : ∀ k x, 0 < x → weights (2*k+1) x = gW k x) :
    ∃ c : ℝ, ∀ x : HalfArray (j+1), ArrayRowsPositive x → ArrayAdjacentSeparated x →
      (Matrix.of fun a b : Particle (j+1) => generalSpatialKernel weights j g
        (besqSpatialLevel a.1) (x a.1 a.2) (besqSpatialLevel b.1) (x b.1 b.2)).det =
      c * ((∏ k : Fin ((j+1)-1),
          (arrayWeightedEqualMatrix (eW k.val) (arrayOddRow x k.val) (arrayEvenRow x k.val)).det *
          (arrayWeightedUnequalMatrix (gW k.val) (arrayEvenRow x k.val) (arrayOddRow x (k.val+1))).det) *
        (Matrix.of fun i k : Fin (j+1) => g i (topRow (by omega) x k)).det) := by
  let hn : 0 < j+1 := by omega
  let b := virtualHalfArrayBirth (j+1)
  let w := virtualHalfArrayWidth (j+1)
  let e := virtualHalfArraySourceEquiv hn
  let f := virtualHalfArraySlotEquiv hn
  let clock (a : Fin (2*((j+1)-1)+1)) : Fin (2*j+1) :=
    ⟨a.val,by have := a.isLt; omega⟩
  let G := generalSpatialPairing weights j g
  let Gv := G.submatrix e e
  have hG : Gv.det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hMoment
  let c₀ := virtualLiteralMultiplier (virtualHalfArray_balance_zero (j+1))
    (virtualHalfArray_balance_step (j+1)) (virtualHalfArrayBirthTerminal hn) Gv
  refine ⟨c₀, ?_⟩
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
    generalSpatialForward weights j (av a) (e s) (u a)
  let B : Matrix (VirtualSlot w) (VirtualSource b) ℝ := Matrix.of fun a s =>
    generalSpatialBackward weights j g (av a) (e s) (u a)
  let T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ := Matrix.of fun a z =>
    generalSpatialPropagation weights j (av a) (av z) (u a) (u z)
  let F : Matrix (Fin (j+1)) (Fin (j+1)) ℝ := Matrix.of fun i k =>
    g i (topRow hn x k)
  have hLaws := generalSpatialKernel_productLaws weights hm hc hw j hlocal g hg hterminal hMoment
  have hAC (s : VirtualSource b) (a : VirtualSlot w) (ha : a.1 < s.1) : A s a = 0 := by
    exact hLaws.forward_zero (av a) (e s)
      (by rw [hBirthLevel s]; exact not_le.mpr ha) (u a)
  have hTC (a z : VirtualSlot w) (ha : z.1 ≤ a.1) : T a z = 0 :=
    hLaws.causal (av a) (av z) (not_lt.mpr ha) (u a) (u z)
  have hBirth (a : Fin (2*((j+1)-1)+1)) (i : Fin (b a)) (k : Fin (w a)) :
      A ⟨a,i⟩ ⟨a,k⟩ = 1 := by
    change generalSpatialForward weights j (clock a) (e ⟨a,i⟩) (u ⟨a,k⟩) = 1
    rw [← hBirthLevel (⟨a,i⟩ : VirtualSource b)]
    exact generalSpatialForward_at_birth weights j _ (huv ⟨a,k⟩)
  have hTerm (i k : Fin (j+1)) :
      B ⟨Fin.last _, virtualHalfArrayBirthTerminal hn (e.symm i)⟩ (e.symm k) = F k i := by
    let q : VirtualSlot w := ⟨Fin.last _,virtualHalfArrayBirthTerminal hn (e.symm i)⟩
    have hLast : av q = Fin.last (2*j) := by apply Fin.ext; simp [av, clock, q]
    have hU : u q = topRow hn x i := by
      rw [hRead q]
      simp only [q, Fin.val_last, e, virtualHalfArrayBirthTerminal_symm_val]
      exact arrayAt_top_readout hn x i
    change generalSpatialBackward weights j g (av q) (e (e.symm k)) (u q) = F k i
    rw [hLast, e.apply_symm_apply, generalSpatialBackward_at_terminal weights j g k (huv q), hU]
    rfl
  have hSample : (Matrix.of fun a z : Particle (j+1) =>
       generalSpatialKernel weights j g (besqSpatialLevel a.1) (x a.1 a.2)
        (besqSpatialLevel z.1) (x z.1 z.2)).submatrix f f =
      B*Gv⁻¹*A-T := by
    rw [← virtualExtendedKernel_sample_eq_matrix e (generalSpatialBackward weights j g)
      (generalSpatialForward weights j) (generalSpatialPropagation weights j) G av u]
    ext a z
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hLevel]
    rfl
  have hSquare : (Matrix.of fun a z : Particle (j+1) =>
       generalSpatialKernel weights j g (besqSpatialLevel a.1) (x a.1 a.2)
        (besqSpatialLevel z.1) (x z.1 z.2)).det = (B*Gv⁻¹*A-T).det := by
    rw [← hSample, Matrix.det_submatrix_equiv_self]
  rw [hSquare]
  have hProduct := virtualHalfArray_full_det_product hn x Gv hG A B T eW gW F
    hAC hTC hBirth ?_ ?_ hTerm
  · exact hProduct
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
    change generalSpatialPropagation weights j (av p) (av q) (u p) (u q) = _
    rw [h1,h2,generalSpatialPropagation_adjacent weights (fun k x hx => (hw k x hx).le) j a₀ (huv p) (huv q),h3,h4]
    have hm : a₀.val%2=0 := by dsimp [a₀]; omega
    have hd : a₀.val/2=k.val := by dsimp [a₀]; omega
    rw [hm,ite_eq_left rfl]
    change weights (2*k.val) (arrayOddRow x k.val i) * _ = _
    rw [hEven k.val _ (by rw [← h3]; exact huv p)]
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
    change generalSpatialPropagation weights j (av p) (av q) (u p) (u q) = _
    rw [h1,h2,generalSpatialPropagation_adjacent weights (fun k x hx => (hw k x hx).le) j a₀ (huv p) (huv q),h3,h4]
    have hm : a₀.val%2≠0 := by dsimp [a₀]; omega
    have hd : a₀.val/2=k.val := by dsimp [a₀]; omega
    rw [ite_eq_right hm]
    rw [show a₀.val = 2*k.val+1 from rfl,
      hOdd k.val _ (by rw [← h3]; exact huv p)]
    have hne := (hsep k.val k.isLt).2 i l
    by_cases hlt : arrayEvenRow x k.val i < arrayOddRow x (k.val+1) l
    · simp [hlt, hlt.le]
    · have hle : ¬ arrayEvenRow x k.val i ≤ arrayOddRow x (k.val+1) l :=
        fun h => hlt (lt_of_le_of_ne h hne)
      simp [hlt, hle]

end MatrixBMDrift.AppendixB
