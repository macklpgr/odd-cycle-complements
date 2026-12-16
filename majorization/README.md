# Polygonal majorization

[Full.lean](src/Full.lean) constructs a planar majorant for an arbitrary cyclic list in a CAT(0) space and applies the finite planar theorem to it. The statement of `cat0_witness` takes a metric space, its CAT(0) hypothesis, an integer \(m\ge2\) and the list. The majorant, split and probability vector are produced in the proof.

## Provenance

Tejasvi Singh Tomar supplied the polygonal majorization theorem in the ancillary material for [Euclidean prices for tensors and graphs, version 5, Proposition 10.4, p. 56](https://hexagonmath.org/pdf/2612.00226v5#page=56). The [original files](upstream/) are from [anc/lean at commit 9f03cecf86ec89d913babc70d65d04c19db5d66b](https://github.com/tejasvi/euclidean-prices-tensors-graphs/tree/9f03cecf86ec89d913babc70d65d04c19db5d66b/anc/lean). Their [Apache 2.0 license](upstream/LICENSE) and original Lean 4.35.0 toolchain declaration are retained.

## Adaptation

The 28 files in [src/CapsetPaper](src/CapsetPaper/) adapt the metric theory and polygonal construction to Lean 4.24.0 and the Mathlib revision used by the other proofs. Their headers mark the changes. The port adjusts module syntax, tactics and proof terms. [UnitAngle.lean](src/UnitAngle.lean) provides a spherical angle triangle inequality needed with this Mathlib version.

[Main.lean](src/CapsetPaper/PartII/Maj/Main.lean) adapts the majorization statement and proof to the polygon convention in [PolygonTurn.lean](../lean/PolygonTurn.lean). The geometric bound uses [TomarGraph.lean](../lean/TomarGraph.lean), the [finite split proof](../formal/OddComplements.lean) and [Full.lean](src/Full.lean). The [original reduction](upstream/CapsetPaper/PartII/Prop104.lean) is available for comparison.

The [manifest](manifest.sha256) covers the 30 active sources and 33 upstream files. From this directory run `shasum -a 256 -c manifest.sha256` to check it. Use [the package instructions](../README.md) to compile the active sources. The upstream snapshot is retained for provenance and lies outside the active import graph.
