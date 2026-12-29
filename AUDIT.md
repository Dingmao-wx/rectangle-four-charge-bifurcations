# Verification record

Lean 4.19.0 (6caaee842e94, Release) and mathlib v4.19.0 (c44e0c8ee63ca166450922a373c7409c5d26b00b).

All six source files were checked in an empty build directory against precompiled dependencies at the locked revisions. Only the new build directory and the dependencies' compiled libraries were placed on the Lean search path. The following commands describe that check with the search path already set.

```sh
for m in Kernel Axis Potential Geometry Rectangle Audit
do
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

The check succeeded. The [README](README.md) gives portable Lake commands. The checked source files were compared byte for byte with the distribution. No proof placeholders, new axioms or native decision procedures are used.

## Axiom report

```text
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
