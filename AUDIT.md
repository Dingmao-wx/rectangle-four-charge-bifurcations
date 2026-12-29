# Verification record for the second edition

Lean 4.19.0 (6caaee842e94, Release), mathlib v4.19.0 (c44e0c8ee63ca166450922a373c7409c5d26b00b). The package manifest records the exact dependency revisions.

The proofs were built in an empty directory with warnings treated as errors. The search path contained only that directory and the precompiled libraries at the locked revisions. The commands below assume this search path. The [README](README.md) gives the portable Lake workflow.

```sh
for m in Kernel Axis Potential Geometry Rectangle PowerBase PowerAxis \
  PowerCompare PowerPotential PowerGeometry PowerCount PowerLimit \
  PowerSharp PowerHess PowerEnd PowerPlot Audit PowerAudit
do
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

All checked sources were compared with the release. The original six Lean files are unchanged. No proof placeholders, extra axioms or native decision procedures are used.

## Interpretation

- `Regular` requires each squared distance to be strictly positive. Each term of `V` raises that squared distance to the real power $-p/2$.
- `ZeroField` evaluates three coordinate derivatives of the potential. `Hess` evaluates the second derivative along an arbitrary line. The sign theorems identify its entire quadratic form.
- `bifurcation` asserts set equalities as well as cardinalities. `short_root` identifies the selected positive coordinate throughout the domain used in the one-sided limit.
- `plot_iff` checks the formula used in the right panel. Rendering and numerical sampling are outside the proof.
- `coulomb_regression` proves equality with the first edition's set for the exponent one.

## Axiom reports

The statements below are the outputs of `#print axioms` from [PowerAudit](lean/PowerAudit.lean) and [Audit](lean/Audit.lean).

```text
'Riesz.column' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.planar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.on_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.root_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.Root.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.bifurcation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.short_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.merging' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.coulomb_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.hess_center' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.hess_off_center' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.critical_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.coulomb_regression' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.plot_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.planar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.column' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.on_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.axis_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.root_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.bifurcation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rectangle.count' depends on axioms: [propext, Classical.choice, Quot.sound]
```
