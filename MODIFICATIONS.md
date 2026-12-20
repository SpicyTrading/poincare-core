# Changes from upstream

Upstream: [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture) at commit
`62db01af9388dc1d9b56b66d6674f4c09b2318a2` (Apache-2.0). Every file in `PoincareCore/` was changed
from the upstream sources as follows. The scripts that made the changes are in `scripts/`.

Trimmed, merged, and packaged for Left to Solve by Jonathan Hart Ellis, with Claude (Anthropic). Mathematics and original Lean proofs by the FrenzyMath PoincareConjecture authors.

1. **Trimmed.** Only the declarations that the topological Poincaré theorem
   (`PoincareMT.topologicalPoincareSkeleton`) depends on were kept, as read from the compiled
   upstream library, together with the instances and coercions they need.
2. **Patched.** 39 small source patches (`scripts/data/patches.json`): names and notation that
   came from dropped modules, explicit names for anonymous instances, explicit arguments or
   universes where merging changed elaboration, raised heartbeat or instance-search limits, one
   lowered instance priority, and small proof repairs (for example a `simpa` set that a merged
   Mathlib simp lemma changed).
3. **Minified.** Comments and docstrings removed; private and local names and instance names
   shortened (`scripts/data/namemap.frozen.json`); lines joined; common Mathlib types given short
   local notations inside each file; options set once per file.
4. **Merged.** The 22,517 upstream modules that remain were merged into 498 files,
   `PoincareCore/Part001.lean` to `PoincareCore/Part498.lean`, in dependency order
   (`scripts/data/groups.frozen.json` lists the upstream modules in each file). Thirteen clashing
   public names were renamed, and instances left out of scope by trimming were re-added as local
   instances.
5. **Deduplicated.** Three theorems whose statement and proof repeated an earlier one were turned
   into aliases.
6. **Added.** `PoincareMT.R3H2` at the end of `Part498.lean`: the topological Poincaré theorem in
   the exact form of the Left to Solve step R3.H2 (6 lines). `PoincareCore/Main.lean` (added in
   v1.1.0) states upstream's two Comparator endpoints under readable names,
   `PoincareCore.smoothPoincare` and `PoincareCore.topologicalPoincare`, and proves them from the library.
7. **Renamed.** Module names were changed to `PoincareCore.PartNNN`, and import lines already
   implied by other imports were dropped.
8. **Build fixes.** In `Part036.lean` and `Part169.lean` the build script removed a namespace that no
   longer exists from one `open` line.
9. **Notices.** Each file starts with a short header naming the upstream project and carrying the
   copyright lines of the upstream files merged into it.
