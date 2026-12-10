# Third-party notices

The mathematical libraries bundled under `vendor/` are distributed with
this formalisation under the Apache License 2.0 in [LICENSE](LICENSE).
Their exact executable source identities are listed in
[verification/lean-sources.json](verification/lean-sources.json).
Existing copyright, licence and attribution headers, where present in
included source, are retained. The Python Lean lexer is adapted from the
Apache-2.0 Ehrhart polynomial formalisation's verification lexer.

Lean, Mathlib and the other external packages are obtained separately at
the exact revisions in [verification/source.json](verification/source.json).
They retain their own licences and notices in those source distributions.
Lean and Mathlib use Apache-2.0. Lean's distribution also includes third-party
runtime components and its own `LICENSES` notices. The external sources,
compiled libraries and checker binaries are excluded from this package.

The verification excerpts are text records of earlier commands. Their
selection and hashes are described in
[VERIFICATION_REPORT.md](VERIFICATION_REPORT.md).
