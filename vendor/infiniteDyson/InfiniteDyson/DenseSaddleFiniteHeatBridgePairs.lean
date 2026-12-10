module

public import InfiniteDyson.DenseSaddleFiniteHeatBridgeEnumeration
public import InfiniteDyson.DenseSaddleClosedCutoff

/-! Exact native tuple for the paired finite source configuration,
including its optional central atom. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal BigOperators Polynomial

namespace InfiniteDyson
noncomputable section

def denseSaddleNativePoleIndex (origin : Bool) (N : ℕ) :=
  Fin (if origin then 1 else 0) ⊕ (Fin N × Bool)
  deriving Fintype, DecidableEq

def denseSaddleNativePoleNode (a : ℕ → ℝ) (origin : Bool) (N : ℕ) :
    denseSaddleNativePoleIndex origin N → ℝ :=
  Sum.elim (fun _ => 0) (fun p => if p.2 then a (p.1.val+1) else -a (p.1.val+1))

theorem sum_dirac_denseSaddleNativePoleNode (a : ℕ → ℝ) (origin : Bool) (N : ℕ) :
    (∑ i : denseSaddleNativePoleIndex origin N,
      Measure.dirac (denseSaddleNativePoleNode a origin N i)) = denseRootsWithOrigin a origin N := by
  classical
  change (∑ i : Fin (if origin then 1 else 0) ⊕ (Fin N × Bool),
    Measure.dirac (denseSaddleNativePoleNode a origin N i)) = _
  rw [Fintype.sum_sum_type]
  simp only [denseSaddleNativePoleNode, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [denseRootsWithOrigin, densePairRoots, ← Fin.sum_univ_eq_sum_range]
  cases origin <;> simp [add_comm]

/-- Literal finite configuration mass, retaining the optional zero atom
and all pair multiplicities. -/
theorem configuration_ofTuple_mass_denseSaddleNativePoleNode
    {n : ℕ} (a : ℕ → ℝ) (origin : Bool) (N : ℕ)
    (e : Fin n ≃ denseSaddleNativePoleIndex origin N) :
    (Configuration.ofTuple (fun i => denseSaddleNativePoleNode a origin N (e i))).mass =
      denseRootsWithOrigin a origin N :=
  (configuration_ofTuple_mass_of_equiv e _).trans (sum_dirac_denseSaddleNativePoleNode a origin N)

/-- The paired plus optional-origin native diagonal has the exact
right-line pole sum used by the finite source contour partitions. -/
theorem finiteGaussianHeatDualKernel_diagonal_vertical_pairs
    {n : ℕ} (a : ℕ → ℝ) (origin : Bool) (N : ℕ)
    (e : Fin n ≃ denseSaddleNativePoleIndex origin N)
    {t : ℝ} (ht : 0 < t) (x B : ℝ) :
    finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i))
      t.toNNReal x t.toNNReal x =
      (((2*Real.pi*t : ℝ):ℂ))⁻¹ *
        ∑ i : denseSaddleNativePoleIndex origin N,
          Complex.exp (-(((x-denseSaddleNativePoleNode a origin N i : ℝ):ℂ)^2)/(2*(t:ℂ))) *
            ∫ s : ℝ, Complex.exp (((B:ℂ)+Complex.I*(s:ℂ)-x)^2/(2*(t:ℂ))) *
              finiteLagrangeWeight univ (fun j => (denseSaddleNativePoleNode a origin N j:ℂ)) i
                ((B:ℂ)+Complex.I*(s:ℂ)) :=
  finiteGaussianHeatDualKernel_diagonal_vertical_real e _ ht x B

end
end InfiniteDyson
