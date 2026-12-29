# Equilibria of four equal charges at the corners of a rectangle

[Paper (PDF)](paper/rectangle.pdf) · [LaTeX source](paper/rectangle.tex) · [Lean theorem](lean/Rectangle.lean) · [Verification record](AUDIT.md)

For four unit charges at $(\pm a,\pm1,0)$ with $a\ge 1$, the Coulomb field vanishes at exactly five points for $a<\sqrt{2}$ and exactly three for $a\ge\sqrt{2}$. Every zero lies on a coordinate axis in the plane of the charges. The paper gives the unique positive radii implicitly and proves a two-sided bound for the pair that merges at the center.

## Check the proof

Use Lean through elan and run these commands from the repository root. The first run needs network access for the pinned dependencies and their cache.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The Lean toolchain and mathlib are pinned to v4.19.0. The manifest locks the transitive dependencies. The audit prints the definitions, statements and axiom dependencies. All declarations below are in the `Rectangle` namespace.

| File | What to check |
| --- | --- |
| [Potential](lean/Potential.lean) | `ZeroField` uses all three partial derivatives of the potential on the complement of the charges. `planar` derives the two planar equations. |
| [Kernel](lean/Kernel.lean) | `column` proves the strict comparison by a uniform derivative bound. |
| [Axis](lean/Axis.lean) | `axis_test`, `root_iff` and `Root.unique` give the exact axial criterion. |
| [Geometry](lean/Geometry.lean) | `on_axis` and `classify` treat arbitrary positive half-lengths. |
| [Rectangle](lean/Rectangle.lean) | `bifurcation` identifies the sets and unique radii, `collapse` bounds the short-axis radius, and `count` gives the cardinality. |

## Compile the paper

From the repository root with a TeX Live installation including newtx and TikZ, run

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error rectangle.tex
pdflatex -no-shell-escape -halt-on-error rectangle.tex
```

The illustrated coordinates are rounded. The proof uses exact real arithmetic throughout.
