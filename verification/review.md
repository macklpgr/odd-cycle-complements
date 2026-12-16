# Source comparison and scope of review

[Paper](../paper/main.pdf) · [Proof guide](guide.md)

## What was known

The comparison uses [Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, v5, 13 December 2026](https://hexagonmath.org/2612.00226v5). The public version list showed five versions when checked on 16 December 2026. Conclusions below concern those specific sources.

| Reference | Contribution and boundary |
|---|---|
| [Tomar, pp. 55–57](https://hexagonmath.org/pdf/2612.00226v5#page=55), Conjectures 10.3 and 10.6, Proposition 10.4, Remark 10.5 | Gives the constant, attaining tripod, vertex weights, score and majorization reduction. The two estimates in (27) are proposed without proof. The balanced split and the unrestricted geometric bound are conjectured. |
| [Tomar, pp. 25–30](https://hexagonmath.org/pdf/2612.00226v5#page=25), Theorems 8.6 and 8.12, Lemma 8.9 and Propositions 8.10–8.11 | Covers the bound on Ptolemaic pseudometrics at \(2\le m\le7\) and the optimal three-class partition at every size. The partition comparison alone does not control arbitrary CAT(0) lists. Section 9 here uses its square-root cut test to find the next partitions and adds a separate analysis of the largest error over every cyclic shift. |
| [Anand, v1, p. 2](https://arxiv.org/pdf/2611.36285v1#page=2), Theorems 1.1–1.2 | The pentagon bound was known. |
| [Wang, Cao, Li and Gao, v1, pp. 16, 18 and 22](https://arxiv.org/pdf/2611.37796v1#page=22), Theorems 11 and 13, Proposition 18 | Treats ordinary odd cycles, including equality. At five vertices, relabelling by multiplication by two sends the cycle to its complement. Their two alternating pairs become consecutive classes with normalized distances \(35/36,7/12,7/12\). At larger sizes the degrees differ. |
| [Dumitrescu, v4, pp. 2–3](https://arxiv.org/pdf/0912.3929v4#page=2), Theorems 2 and 5 | The all-pairs estimate gives \(D\le m(m+1)S/2\). Combined with \(D\le n^2 C/4\) it leaves the gap \((m-1)/(2m(m+1))\) identified by Tomar. |

The unpublished *A wider angle bound for balanced collapse* developed the clipping, mixture and sufficient angle argument in an earlier AI-assisted stage of this same project. Its [companion Lean file](../lean/AngleBound.lean) contains the local 60-degree calculation. Its SHA-256 is `7c9f1a39767fee304d9dae5c8ccc868f57e4b8b9c51bd2ea55dd87eaec5f5b5a`. This is part of the project’s development history and provides no independent review. The [majorization port](../majorization/README.md) has separate provenance.

## Normalizations and dependencies

The complement sum counts unordered edges once. The normalization \(C\) is twice an ordered expectation. A diagonal term vanishes, but two distinct occurrences at the same site still count as two labels. The line measure of separators of a segment is twice its length. The paper consequently identifies \(C_{\rm far}\) with \(I/2\), takes \(H\le0\) in the first class and subtracts the absolute crossing penalty. These conventions agree with [Tomar, pp. 56–57](https://hexagonmath.org/pdf/2612.00226v5#page=56).

The geometric theorem uses no spectral hypotheses. For the rank corollary, [Tomar, pp. 8 and 22–24](https://hexagonmath.org/pdf/2612.00226v5#page=22) gives the following route.

* Equation (18) uses asymptotic spectrum duality. H1 identifies wire prices with distances on the metric quotient. H5 and H6 give the extension and CAT(0) comparison. See also [*Euclidean geometry in the asymptotic spectrum of tensors*](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026), Section 2.2, Corollary 3.4 on p. 15 and Theorem 4.3 on p. 21.
* [Zhou, v3, Lemma 5.1, p. 46](https://arxiv.org/pdf/2610.34273v3#page=46) gives the quadratic constraint over arbitrary fields. The formulation used here follows Tomar’s Theorem 8.3 and [Appendix C](https://hexagonmath.org/pdf/2612.00226v5#page=61). That route uses H3 for finite fields.
* Grouping produces the wire counts \(m^2-1,m-1,m-1\). Their reciprocals satisfy the strict triangle inequalities. The lower bound uses H13 for these rectangular formats, as stated on p. 23 of Tomar. The public code states the result in [Rectangle.Consequences.minimum](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean). The square exponent by itself would not suffice. The external rank library was not rebuilt here.

## Internal review

The adversarial checks focused on degeneracies in the split, equality in the majorization transfer, the two different perturbation scales, and the four-site example. The radial lemma now explicitly assumes boundary order. Its proof uses intersection of alternating diagonals both to order the imbalance and to control a decreasing distance. The angle test concerns the interiors of edges. A bound on angles only at vertices fails.

For the exact endpoint, an error of order \(\delta/\sqrt m\) can dominate the dispersion \(h\). The proof recenters the mass perturbation when an entry approaches the putative extremum. The resulting gap is \(O(h/m^2)\), enough to obtain potential differences \(o(h)\) even as \(h/\delta\) tends to zero. The lower construction independently checks feasibility of the optimizing variation. The finite arithmetic and numerical tests are described in the [guide](guide.md).

The first independent internal reading covered the geometric argument, the initial unrestricted stability proof and the original formal scope. The second covered the stronger radial gain, the explicit localization constants, the unrestricted transition, the first-order shape theorem and the written fixed-block formula. Revisions include the projection degeneracy in Lemma 5, minimization in both cut endpoints, identification of the reversed median, the perturbation when dispersion tends to zero, and the explicit change of means after removing the exceptional point.

The third reading focused on the hand proof of Section 9, including both tied cut patterns, all cyclic shifts and the last interval. It found no counterexample. The main concern was whether the capacity formula could have zero denominator. When \(AB\) is the unique large pair, both other distances are strictly smaller, so \(\alpha,\beta>w\ge0\). Only the third arm can vanish. The revised proof treats that case directly, states when the cut comparison is strict and explains how to invert the last bound at both endpoints. For 11 and 13 labels a separate projection calculation checks the entire last interval on each of 1,120 forced cut triples.

The third reader also compared the displayed fixed-block definitions and theorem statement with formula (45), taking the fixed-block result as given. The proof code and the unrestricted transition were outside that review. The fixed-block theorem has its own [Lean replay](lean.log). Section 9 allows arbitrary orders and multiplicities and remains a hand proof.

These are internal mathematical and software checks. A search of public sources cannot establish priority exhaustively.
