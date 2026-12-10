module
public import MatrixBMDrift.AppendixAGlobalExistenceUniqueness
public import MatrixBMDrift.AppendixAGlobalDynkin
public import MatrixBMDrift.AppendixAGlobalBarrier
public import MatrixBMDrift.AppendixAGlobalLyapunov

/-!
# Checked maximal local part of Appendix A

The public construction is
`DiffusionFamily.IsAdmissible.exists_unique_appendix_maximal_localSDE`.
It constructs a same-basis, strongly adapted maximal local solution of (50),
its canonical noise and its actual positive lifetime. Compact chart exits,
consistency, gluing, maximality and same-basis uniqueness are proved.

`AppendixChartSystem.stopped_dynkin` supplies the exact bounded-chart test
identity when the Brownian drivers have the requisite pairwise and joint
increment independence. `appendix_barrier_generator_zero` supplies the literal
positive reciprocal-gauge differential identity.
The combined Feller potential has the exact localized Itô generator and
dominates the scalar endpoint potentials and the reciprocal gauge.

Infinite lifetime, exclusion of collision/boundary escape, identification with
the externally conditioned law, and §5.3 local-time identities are not asserted.
-/
