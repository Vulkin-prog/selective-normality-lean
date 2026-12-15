# Selective normality and algebraic rigidity of multiplicative traces

Lean 4.37.0-rc2 development for Brice Pouly’s [Zenodo article](https://doi.org/10.5281/zenodo.23318326). **One partial Palomar project.** The probability and positive completion arguments are still open. Nothing has been submitted.

The [research log](docs/findings.md) tracks all 29 printed results, proposed improvements, proof boundaries and tests. In particular, the development proves simultaneous oscillation at least one on all three quadratic traces for a common sparse reservoir, with a stronger robustness theorem. It also gives a sharper executable descent and a polynomial norm criterion.

[Unit oscillation and quadratic norms](docs/unit-oscillation.pdf) gives the arguments with links to the [proof revision](https://github.com/Vulkin-prog/selective-normality-lean/tree/c715659ad844c73a793c94d1f4e0fa0dd41e018d) and a separate computability argument. The [TeX source](docs/unit-oscillation.tex) is included.

## Reproduction

Use the [pinned toolchain](lean-toolchain) and [manifest](lake-manifest.json).

```sh
lake exe cache get
lake build
python3 scripts/axioms.py
python3 scripts/check_examples.py
lake comparator --paranoid --json
```

The [challenge](Challenge.lean) has 118 deliberate statement holes. The [solutions](Solution.lean) and [research library](SelectiveNormality) contain the proofs. See the [comparison report](docs/comparator-report.json), [validation record](docs/validation.json), [axiom inventory](docs/axioms.json) and [independent certificate tests](docs/diagnostics.json). Comparison requires the Palomar comparator and its checkers installed.

The [source manifest](docs/source.json) and [concordance](docs/concordance.md) identify the original edition. Check the archive and indexed source spans with `python3 scripts/check_sources.py`.

[Apache 2.0](LICENSE) applies to the software. The paper retains [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [credits](NOTICE) and [reuse manifest](docs/reuse.json). OpenAI Codex (GPT-6) prepared the development at the author’s request. The author’s personal verification is not implied.
