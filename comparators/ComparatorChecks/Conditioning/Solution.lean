module

public import MatrixBMDrift.Conditioned
public import MatrixBMDrift.BesqCorollary16
public import MatrixBMDrift.Section3Theorem

open MatrixBMDrift Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift.ComparatorConditioning

public theorem theorem14 (n : ℕ) :
  ∀ (δ : ℝ) (μ : Chamber n), 2 ≤ δ →
    (∀ i, ∃ L : ℝ → Measure RealPath, IsWideBESQ δ (μ.val i / 2) L) ∧
    ∀ laws : Fin n → ℝ → Measure RealPath,
      (∀ i, IsWideBESQ δ (μ.val i / 2) (laws i)) →
      ∃ Q : MarkovSemigroup (Row n),
        (∀ x : Chamber n,
          let P := independentLaw laws x.val
          let A := noCollision (n := n) (Set.Ioi 0)
          0 < P A ∧ HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
        ∀ (x : Chamber n) (t : Time), 0 < t →
          HasDensityOn (Q.kernel t x.val) volume (positiveChamber n)
              (driftSpectralDensity (δ / 2 - 1) μ.val t x.val) := by
  exact MatrixBMDrift.theorem14 n

public theorem corollary16 {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ) (x μ : Chamber n)
    (L K : Fin n → ℝ → Measure RealPath)
    (hL : ∀ i, IsWideBESQ δ (μ.val i / 2) (L i))
    (hK : ∀ i, IsWideBESQ δ (x.val i / 2) (K i)) :
    let A := noCollision (n := n) (Ioi 0)
    (ProbabilityTheory.cond (independentLaw L x.val) A).map (observe 1) =
      (ProbabilityTheory.cond (independentLaw K μ.val) A).map (observe 1) := by
  exact MatrixBMDrift.corollary16 δ hδ x μ L K hL hK

public theorem section3 (n : ℕ) :
  ∀ (D : DiffusionFamily) (rate : Row n),
    D.IsAdmissible → D.AsymptoticallyOrdered →
    StrictMono rate → (∀ i, 0 ≤ rate i) →
    ∃ Q : MarkovSemigroup (Row n),
      (∀ x ∈ orderedIn D.interval n,
        let P := independentLaw (fun i => D.paths (rate i)) x
        let A := noCollision (n := n) D.interval
        0 < determinantH D.eigenfunction rate x ∧
        P A = ENNReal.ofReal
          (determinantH D.eigenfunction rate x / ∏ i, D.eigenfunction (rate i) (x i)) ∧
        HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
      ∀ x ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
        HasDensityOn (Q.kernel t x) volume (orderedIn D.interval n)
          (generalConditionedDensity D.eigenfunction D.p rate t x) := by
  exact MatrixBMDrift.section3 n

end MatrixBMDrift.ComparatorConditioning
