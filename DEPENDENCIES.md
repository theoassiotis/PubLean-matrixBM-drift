# Dependencies

Lean is fixed at 4.35.0. Mathlib is fixed at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. All public transitive
revisions appear in [verification/source.json](verification/source.json)
and the Lake manifests. The package uses TOML Lake configuration.

Six companion source libraries are local path dependencies. Their library
names, namespaces and import paths are preserved.

| Local package | Mathematical source | Direct companion requirements |
| --- | --- | --- |
| `leanInterlacingDiffusions` | `InterlacingDiffusions` | `laguerrePilot`, `matrixBougerol` |
| `infiniteDyson` | `InfiniteDyson` | `leanInterlacingDiffusions`, `laguerrePilot`, `matrixBougerol`, `detStructures` |
| `detStructures` | `DetStructures` | None |
| `matrixBougerol` | `MatrixBougerol` | `laguerrePilot`, `cauchyMoments` |
| `laguerrePilot` | `LaguerrePilot`, `LaguerreGeneral`, `LaguerreEvolution` | None |
| `cauchyMoments` | `CauchyMoments` | None |

Every local requirement resolves inside `vendor/`. The root lockfile's
resolved versions govern the graph. Nested manifests use the same public
pins and the same local source directories. This preserves the existing
root override of the Interlacing dependency used by Infinite Dyson.
Executable source identities are recorded in
[verification/lean-sources.json](verification/lean-sources.json).

Comparator modules retain their original `ComparatorChecks.*` names under
`comparators/ComparatorChecks/`. The separate Lake library uses `srcDir` to
preserve these imports and all theorem identifiers.

The six bundled TOML configurations route their build artifacts to
`.lake/vendor-build/<package>` at the project root. The source directories
remain under `vendor/`. This lets the supported Comparator sandbox compile
local dependencies using its existing writable root `.lake` grant.
