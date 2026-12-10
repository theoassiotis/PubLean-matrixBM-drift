module
public import MatrixBMDrift.UnitarySchurRankStabilityClosed
public import MatrixBMDrift.UnitaryBesselConfluence
public import Mathlib.Topology.Algebra.MvPolynomial

/-! # Continuous polynomial characters agree with the confluent Schur value -/
@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology
namespace MatrixBMDrift.CompactHaarSchur

/-- Any continuous extension of the ordinary strict-node monomial alternant
quotient is the repository's literal confluent divided-jet value. -/
theorem continuous_eq_singleAlternant_monomials_of_strict {n : ℕ}
    (F : Row n → ℝ) (hF : Continuous F) (ell : Fin n → ℕ)
    (hstrict : ∀ y : Row n, StrictMono y →
      F y * (Matrix.vandermonde y).det = (Matrix.of fun i j => y i^(ell j)).det)
    (x : Row n) (hx : Monotone x) :
    F x = singleAlternant (fun j z => z^(ell j)) x := by
  have hleft := hF.continuousAt.tendsto.comp (tendsto_strictRowApproximation x)
  have hright := tendsto_singleAlternant_strictRowApproximation x hx
    (fun j z => z^(ell j)) (fun _ _ => by fun_prop)
  have he : (fun ε => singleAlternant (fun j z => z^(ell j)) (strictRowApproximation x ε)) =ᶠ[
      𝓝[Set.Ioi (0 : ℝ)] 0] (fun ε => F (strictRowApproximation x ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let y := strictRowApproximation x ε
    have hy : StrictMono y := strictRowApproximation_strictMono x hx hε
    rw [← monomialSchurQuotient_eq_singleAlternant ell y hy.injective]
    unfold monomialSchurQuotient
    apply (div_eq_iff (crossBlockVandermonde_ne_zero y)).mpr
    rw [← det_vandermonde_eq_crossBlock_of_injective y hy.injective]
    exact (hstrict y hy).symm
  exact tendsto_nhds_unique hleft (hright.congr' he)

/-- The real evaluation of an integral multivariate polynomial is continuous. -/
lemma continuous_eval₂_int_real {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    Continuous (fun x : Row n => MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) := by
  simpa only [MvPolynomial.eval_map] using
    (MvPolynomial.map (Int.castRingHom ℝ) p).continuous_eval

/-- An integral polynomial with the ordinary monomial alternant identity has
exactly the confluent Schur value at every ordered row, including collisions. -/
theorem eval₂_eq_singleAlternant_of_monomial_identity {n : ℕ}
    (p : MvPolynomial (Fin n) ℤ) (ell : Fin n → ℕ)
    (hid : ∀ y : Row n,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) y p * (Matrix.vandermonde y).det =
        (Matrix.of fun i j => y i^(ell j)).det)
    (x : Row n) (hx : Monotone x) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) x p =
      singleAlternant (fun j z => z^(ell j)) x :=
  continuous_eq_singleAlternant_monomials_of_strict _ (continuous_eval₂_int_real p)
    ell (fun y _ => hid y) x hx

end MatrixBMDrift.CompactHaarSchur
