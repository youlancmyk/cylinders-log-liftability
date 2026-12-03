# Cylinders and log liftability of projective surfaces

A conditional Lean 4 formalization, together with the companion preprint, of the
argument that a normal projective surface over an algebraically closed field of
positive characteristic containing an open cylinder is log liftable over the
Witt ring.

> **Status: preprint for discussion.** This is a draft circulated for
> independent mathematical review. See the "Scope" section below for exactly
> what the Lean development does and does not certify.

## Author / attribution

**GPT (OpenAI ChatGPT)** proposed the compactification argument in response to
a question about Lee–Nagaoka–Sawahara, Question 1.3, prepared the exposition and
the accompanying Lean code, and assisted with reference checks.

## Contents

- [`CylinderLift.lean`](CylinderLift.lean) — the Lean 4 development.
- [`cylinders-and-log-liftability.pdf`](cylinders-and-log-liftability.pdf) — the companion preprint.

## The mathematical statement

Let `k` be an algebraically closed field of characteristic `p > 0` and
`R = W(k)` its ring of Witt vectors.

- **Theorem 1.** If a normal projective surface `X` over `k` contains a cylinder,
  then `X` is log liftable over `R`.
- **Corollary 2.** A log del Pezzo surface of Picard rank one over `k` that is
  not log liftable over `W(k)` contains no cylinder.

The argument passes from the standard compactification
`S = P¹_k × C` of the cylinder to a resolution of `X` by blowing up points in
the boundary. The reduced exceptional divisor is a union of components of a
boundary that lifts.

## Companion Lean file — scope

The Lean file checks the deduction from **three explicit geometric inputs**,
which are hypotheses of its final theorem:

1. a liftable initial compactification of the cylinder chart;
2. elimination of indeterminacies away from the chart (a finite tower of point
   modifications);
3. lifting across a single boundary point modification.

It uses a surface criterion for relative SNC divisors and a geometric
description of a point modification. The equivalence of the SNC criterion with
an étale-coordinate definition is not proved, and no del Pezzo classification
or Picard-rank calculation is a Lean dependency.

**The development does not yet certify the full theorem from the standard
scheme-theoretic definitions.** The geometric constructions supplying the
inputs are not formalized; the file formalizes the deduction *from* them.

## Building

The code targets **Lean 4.19.0** and **mathlib v4.19.0**. From a checkout of
mathlib at tag `v4.19.0`, with a compatible toolchain:

```sh
lake exe cache get
cp CylinderLift.lean <mathlib4>/
cd <mathlib4> && lake env lean CylinderLift.lean
```

It was verified to compile cleanly (exit code 0, no errors, no warnings, no
`sorry`/`sorryAx`) against Lean 4.19.0 / mathlib v4.19.0. The main theorem
`no_cylinder_of_not_logLiftable` depends only on the standard axioms
`[propext, Classical.choice, Quot.sound]`.

## References

- Stacks Project, Tag 0C5H (resolution of surfaces / elimination of indeterminacies).
- E. Arvidsson, F. Bernasconi, J. Lacini, *On the Kawamata–Viehweg vanishing
  theorem for log del Pezzo surfaces in positive characteristic*, Compositio
  Math. 158 (2022), doi:10.1112/S0010437X22007394 — Proposition 2.9 and the
  proof of Lemma 3.1.
- D.-W. Lee, M. Nagaoka, M. Sawahara, *Cylindricity of log del Pezzo surfaces in
  characteristic five*, arXiv:2611.12341, Question 1.3.
- A. Grothendieck et al., SGA 1, Exposé III, 7.3, arXiv:math/0206203.
