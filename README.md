# PoincareCore

A self-contained Lean 4 library that proves the topological Poincaré conjecture: every compact,
simply connected topological 3-manifold is homeomorphic to the 3-sphere. It is a trimmed, merged
and minified copy of [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
at commit `62db01af`, made so that the proof can be hosted as one pinned dependency and checked
quickly. All of the mathematics is the upstream authors' work; see [NOTICE](NOTICE) and
[MODIFICATIONS.md](MODIFICATIONS.md).

Trimmed, merged, and packaged for Left to Solve by Jonathan Hart Ellis, with Claude (Anthropic). Mathematics and original Lean proofs by the FrenzyMath PoincareConjecture authors.

Pinned to Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

## The theorem

```lean
theorem PoincareMT.R3H2 :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
```

It is stated word for word as step R3.H2 of `PoincareConjecture.poincare_conjecture` on Left to
Solve, so a proof file for that step is one line:

```lean
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R3.H2 := PoincareMT.R3H2
```

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

## At a glance

| | Upstream (files this proof uses) | PoincareCore |
|---|---|---|
| Files | 22,517 | 498 |
| Source size | 151 MB (full import closure) | 99.8 MB |
| Largest file | | 405 KiB |
| Full build | about 38 CPU-hours | about 23 CPU-hours |
| Slowest file | | 18 minutes |

Measured on a 4-core, 15 GB Linux machine. The per-file times in [BUILD-TIMES.tsv](BUILD-TIMES.tsv) add up to 17.5 hours of wall time; CPU time was measured on an earlier build of the same code before the files were renamed. Loading the library and checking the R3.H2 proof from a cold start under a 6 GB memory cap takes under 2 minutes.

## Build and check

```bash
git clone <this repository> poincare-core && cd poincare-core
lake exe cache get        # Mathlib's prebuilt files
lake build                # about 23 CPU-hours; every file is under 30 minutes
lake env lean Check/R3H2.lean
```

The last command should print:

```
'r3h2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reviewing it

1. **Pins.** `lean-toolchain` and `lake-manifest.json` pin Lean `v4.33.1` and Mathlib `0df444a`.
2. **Scan.** `scripts/scan.sh` counts `axiom`, `sorry`, `admit`, `unsafe`, `implemented_by`,
   `extern`, `opaque`, `native_decide` and kernel-skipping options. Every count is 0.
3. **Build.** `lake build` checks every proof with Lean's kernel.
4. **Axioms.** `lake env lean Check/R3H2.lean` shows the theorem uses only the three standard axioms.
5. **Checksums.** `sha256sum -c SHA256SUMS` confirms the files match this release.

Steps 3 and 4 check the proof itself, whatever its source. The scripts in `scripts/` record how the
files were produced from upstream. Regenerating them also needs a full upstream build and the
dependency data read from it, which are not included here because of their size.

## Layout

- `PoincareCore.lean`, `PoincareCore/Part001.lean` to `Part498.lean`: the library.
- `Check/R3H2.lean`: the R3.H2 statement and its one-line proof.
- `scripts/`: the trimming, minifying, merging, renaming and build scripts, with their data.
- `LICENSE`, `NOTICE`, `MODIFICATIONS.md`, `UPSTREAM-MODIFICATIONS.md`: licence and provenance.
- `SHA256SUMS`, `BUILD-TIMES.tsv`: checksums and per-file build times.

## Licence

Apache License 2.0, as upstream. The upstream copyright lines are kept in [NOTICE](NOTICE) and in
the header of each library file.
