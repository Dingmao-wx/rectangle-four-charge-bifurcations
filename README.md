# Four equal Riesz sources on a rectangle

[Second edition (PDF)](paper/rectangle.pdf) · [LaTeX with the phase diagram](paper/rectangle.tex) · [Main theorem](lean/PowerCount.lean) · [Verification record](AUDIT.md)

Put four equal sources at $(\pm a,\pm 1,0)$ with $a\ge1$ and use the potential $V_p(X)=\sum_v\lVert X-v\rVert^{-p}$ for any real $p>0$. The sources are excluded.

| Aspect ratio | Critical points | Count |
| --- | --- | --- |
| $1\le a<\sqrt{p+1}$ | Center and one symmetric pair on each planar axis | 5 |
| $a=\sqrt{p+1}$ | Center with a one-dimensional Hessian kernel and the horizontal pair | 3 |
| $a>\sqrt{p+1}$ | Center and the horizontal pair | 3 |

There are no off-axis points. Every critical point is a saddle in three dimensions. As $a$ approaches the threshold from below, the positive short-axis coordinate $s$ satisfies

$$
\lim_{a\uparrow\sqrt{p+1}}\frac{s^2}{p+1-a^2}
= \frac{3(p+2)}{(p+1)(p+6)}.
$$

For the Coulomb potential this limit is $9/14$. The original Coulomb modules remain unchanged. The new proof identifies the two zero sets at $p=1$.

## Reproduce the verification

Use elan and run the following commands from the repository root. The first run needs network access for dependencies and their cache. The toolchain and mathlib are pinned to v4.19.0 and the manifest fixes transitive revisions.

```sh
cd lean
lake exe cache get
lake build
lake env lean PowerAudit.lean
lake env lean Audit.lean
```

The first audit covers the general theorem and its relation to the original result. The second checks the original Coulomb version. In the general modules, declarations are in the `Riesz` namespace.

| Source | What is verified |
| --- | --- |
| [PowerPotential](lean/PowerPotential.lean) | The potential, its domain, derivatives along lines, planar reduction and Hessian expansion |
| [PowerCompare](lean/PowerCompare.lean) and [PowerGeometry](lean/PowerGeometry.lean) | Products of opposite-side distances, reflection and the full critical set for two positive half-lengths |
| [PowerBase](lean/PowerBase.lean) and [PowerAxis](lean/PowerAxis.lean) | Logarithmic derivative, necessary and sufficient axial criterion, uniqueness and curvature |
| [PowerCount](lean/PowerCount.lean) | `bifurcation` and `count`, including the equality case |
| [PowerLimit](lean/PowerLimit.lean) and [PowerSharp](lean/PowerSharp.lean) | `short_root`, `merging`, `asymptotic` and `coulomb_limit` |
| [PowerHess](lean/PowerHess.lean) and [PowerEnd](lean/PowerEnd.lean) | Diagonal forms, strict descent along the null direction and `coulomb_regression` |
| [PowerPlot](lean/PowerPlot.lean) | `plot_iff`, the exact equivalence used for Figure 1 |

## Rebuild the paper

From the repository root use a TeX Live installation with newtx, TikZ and PGFPlots.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error rectangle.tex
pdflatex -no-shell-escape -halt-on-error rectangle.tex
```

The source draws both panels of Figure 1 without external data. The right panel parametrizes the noncentral branches by $0<s<1$ using equation (4). Numerical sampling is confined to the illustration.
