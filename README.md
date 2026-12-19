# Odd cycle complements in CAT(0) spaces

Mack Grenfell · 16 December 2026

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Proof guide](verification/guide.md) · [Source comparison](verification/review.md) · [Citation](#citation)

> **Review correction · 19 December 2026.** Mack Grenfell did not personally check the mathematical arguments in this paper. The human checking reported on Hexagon for [2612.02946v1](https://hexagonmath.org/2612.02946v1) was entered in error.

For a cyclic list of \(2m+1\) points in a CAT(0) space, let \(E\) be the sum of distances between nonconsecutive pairs. Let \(C\) be twice the greatest expected distance between independent samples from the same probability law on the indices. For every \(m\ge2\),

\[
 E\le \frac{(m-1)(2m+3)^2}{4(m+1)}\,C .
\]

The constant is sharp. Equality for a nonconstant list forces two constant blocks of length \(m\) and a singleton, with prescribed distances and maximizing masses. The paper proves the balanced split proposed by [Tomar](https://hexagonmath.org/pdf/2612.00226v5#page=55). The graph tensor consequence in Section 11 is conditional on the external price, curvature and matrix multiplication results specified there.

## Stability

Normalize \(C=1\) and let \(M_m(t)\) be the worst entrywise distance error after the best cyclic shift, with \(L_m-E\le t\). Theorem 8 proves
\[
 M_m(t)=\sqrt{\frac{m+1}{m-1}t}+\frac{t}{m-1}
 \quad\text{for }0\le t\le\min\{10^{-4}/m,\,1/[64(m^2-1)]\}.
\]
The endpoint of the maximal initial interval is asymptotic to \((9-2\sqrt6)^2/(64m^2)\). Beyond this transition a fourth site improves the limiting bound. Theorem 12 determines the full distance table of nearly worst lists to first order.

Three related questions have different answers. Section 7.3 gives the complete formula when the two blocks and singleton are preserved. Section 8 allows all lists. Section 9 gives the full law for \(m\ge5\) on at most three sites with arbitrary order and multiplicities. Here the error jumps twice, at deficits asymptotic to \(1/(4m)\) and \(1/m\). At \(t=1/m\) it is already at least \(1-1/[4(m+1)^2]\).

## What Lean covers

| Result | Entry point |
|---|---|
| Nonnegative finite split | [OddCycle.balanced_split](formal/OddComplements.lean) |
| CAT(0) bound and explicit probability vector | [OddCycle.Tomar.cat0_witness](majorization/src/Full.lean) |
| Equality and all maximizing measures | [OddCycle.Tomar.cat0_rigidity](lean/Rigidity.lean) |
| Planar attainment at every positive scale | [OddCycle.Tomar.euclidean_attainment](lean/RigidityExample.lean) |
| Exact three-block stability for all deficits, including all shifts | [OddCycle.Stability.exact_blocks](lean/ExactBlocks.lean) |
| Sharp tests for a prescribed split | [Angle](lean/SharpSplit.lean) · [Depth](lean/FixedDepth.lean) · [Uniform gain](lean/SharpDepth.lean) |

The strengthened split gain, integral translations, unrestricted stability, three-site law for arbitrary multiplicities and optimal gain at fixed size are proved by hand. The [guide](verification/guide.md) records the hypotheses and scope of each check.

## Reproduction

Use a POSIX shell from this directory. With Python 3.11 or newer, the following three tests need only the standard library.

```sh
python3 -B verification/geometry.py
python3 -B verification/stability.py
python3 -B verification/three_sites.py
```

To rebuild the paper, use pdfLaTeX with the Palatino and Latin Modern fonts, microtype, TikZ and the other packages listed in [main.tex](paper/main.tex). The figures and bibliography are included.

```sh
out="$(mktemp -d)"
(
  cd paper
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
      -output-directory="$out" main.tex || exit 1
  done
)
printf '%s\n' "$out/main.pdf"
```

The proof checker needs Git, Lean 4.24.0 and a clean Mathlib checkout with its [pinned Lake dependencies](lake-manifest.mathlib.json) and compiled cache. With elan installed and a fresh directory name for the dependency checkout, run

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib-odd
git -C ../mathlib-odd checkout --detach f897ebcf72cd16f89ab4577d0c826cd14afaafc7
(cd ../mathlib-odd && lake exe cache get)
export MATHLIB_ROOT="$(cd ../mathlib-odd && pwd)"
export LEAN4_ROOT="$(lean --print-prefix)"
python3 -B check.py
```

With those dependencies already available, set the two variables and run the last command. [check.py](check.py) uses one worker and temporary build directories. It checks the version pins, compiles the active sources from scratch and queries the [headline declarations](headlines.json) in a joint import. The [transcript](verification/lean.log) includes source hashes and axiom reports. The number of additional Mathlib modules built depends on the cache.

Check file integrity with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

## Credits and manuscript sources

The [majorization notes](majorization/README.md) identify the port of Tejasvi Singh Tomar’s code and the [upstream Apache 2.0 license](majorization/upstream/LICENSE). An earlier AI-assisted stage of this same project developed the clipped collapse argument and a sufficient angle test. Its accompanying [AngleBound.lean](lean/AngleBound.lean) is retained unchanged.

The manuscript is primarily AI-generated. AI systems developed, wrote and internally reviewed the new proofs and formalizations. These checks do not constitute external peer review.

Mack Grenfell licenses the [manuscript sources](paper/) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This grant excludes code and third-party material.

## Citation

[Mack Grenfell](https://orcid.org/0009-0009-6690-5121) (contributor). *Odd cycle complements in CAT(0) spaces*. Preprint, 2026. [hexagon:2612.02946v1](https://hexagonmath.org/2612.02946v1).

The text is primarily AI-generated. The [citation file](CITATION.cff) lists names for contributor credit only.

[GitHub v1](https://github.com/macklpgr/odd-cycle-complements/releases/tag/v1) · [Source and checks at `821bd81f3f16`](https://github.com/macklpgr/odd-cycle-complements/tree/821bd81f3f16366ed4fba286b5fa937e1f0228e1) · [Original release PDF](https://github.com/macklpgr/odd-cycle-complements/releases/download/v1/main.pdf)

SHA-256 of the release PDF

`76592f8aa91e765cd6a932a4a910b9804e868c156833649c04123189e2997499`
