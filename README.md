# Packing 15 unit squares in a square: s(15) ≥ 4

A Lean 4 proof that 15 unit squares, each at any position and rotation and with pairwise
disjoint interiors, cannot fit in a square of side less than 4.

## Theorem

```lean
theorem fifteen_squares_lower_bound (t : ℝ) (c : Fin 15 → ℝ × ℝ) (θ : Fin 15 → ℝ)
    (h : IsUnitSquarePacking 15 t c θ) : 4 ≤ t
```

`IsUnitSquarePacking n t c θ` says that the `n` closed unit squares with centres `c i` and
rotation angles `θ i` all lie in `[0, t] × [0, t]` and have pairwise disjoint interiors. The
definitions are at the top of [`FifteenSquares/Basic.lean`](FifteenSquares/Basic.lean); please
read them, since they determine what the theorem means.

Only the lower bound is formalized. The matching upper bound (the 4 × 4 grid) is not part of
this repository.

## Background

The result `s(15) = 4` is known. See Erich Friedman,
[*Packing Unit Squares in Squares: A Survey and New Results*](https://www.combinatorics.org/ds7),
Electronic Journal of Combinatorics, Dynamic Survey DS7
([web version](https://erich-friedman.github.io/papers/squares/squares.html)). The survey also
credits an earlier proof to S. El Moumni (1999).

The argument here uses an unavoidable set of 14 points, the same points as in the survey's
Theorem 4 (Figure 26): every unit square inside the 4 × 4 square covers one of them
(`unavoidable_points`). Scaling and the pigeonhole principle then rule out 15 squares in any
smaller square.

This does not settle the case of 12 squares, which the survey lists as open.

## Axioms

```
$ lake env lean Axioms.lean
'fifteen_squares_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'unavoidable_points' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry` and no `native_decide`.

## Settings

`autoImplicit` and `relaxedAutoImplicit` are both **disabled**, in `lakefile.toml` and again at
the top of the source file.

## Building

- Lean `v4.37.1` (`lean-toolchain`)
- Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, tag `v4.37.1` (`lakefile.toml`)

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
lake env leanchecker FifteenSquares.Basic   # optional: replay through the kernel
```
