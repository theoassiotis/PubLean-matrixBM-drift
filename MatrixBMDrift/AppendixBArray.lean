module

public import MatrixBMDrift.AppendixBArrayCorrelations
public import MatrixBMDrift.AppendixBArrayMarked

/-!
# Appendix B: the concrete fixed-time alternating array

For a strictly increasing nonnegative finite BESQ drift row, dimension δ≥2,
and strictly positive entrance time, this module exports:

* the actual origin-entrance Gibbs probability law and its top marginal;
* its exact, normalized real product-of-determinants density on independent
  positive ordered rows, including every unequal-width last virtual row;
* its literal upstream expected factorial measures, whose total masses are
  the falling factorials of n² genuine real particle slots;
* continuous correlation densities as finite sums of determinant-product
  marginals against counting-level times product Lebesgue measure;
* continuous bordered Andréief, both on ordered diffuse rows and on arbitrary
  full scalar products with atoms and the exact one-factorial normalization;
* genuine finite Dirac-marked virtual contractions, with marked L¹ derived
  from unmarked scalar L¹ and exact finite-rank scalar pairing updates.

Source: arXiv:2107.05028v2, Appendix B, p.38. The source leaves the suitable
initial conditions implicit; the positive-time BESQ origin Gibbs entrance is
the concrete instance used here. The source's further assertion that all the
correlation densities are minors of a common kernel is not proved here.
There is no field or hypothesis standing in for that missing evaluation.
-/
