# SquarePacking: lower bounds for packing unit squares in a square

A Lean 4 library. `s(n)` is the side of the smallest square that holds `n` unit squares, each at any position and
rotation, with pairwise disjoint interiors.

| Result | Theorem | Status of `s(n)` | What's new |
|---|---|---|---|
| `s(15) ≥ 4` | `SquarePacking.Fifteen.fifteen_squares_lower_bound` | known: `s(15) = 4` | A Lean formalization; none existed before |
| `s(12) > 39/10` | `SquarePacking.Twelve.twelve_squares_gt_39_10` | open: conjectured `s(12) = 4` | A self-contained proof; none existed before |

Only lower bounds are formalized; no packing (upper bound) is constructed here.

## Theorems

```lean
theorem fifteen_squares_lower_bound (t : ℝ) (c : Fin 15 → ℝ × ℝ) (θ : Fin 15 → ℝ)
    (h : IsUnitSquarePacking 15 t c θ) : 4 ≤ t

theorem twelve_squares_gt_39_10 (t : ℝ) (c : Fin 12 → ℝ × ℝ) (θ : Fin 12 → ℝ)
    (h : IsUnitSquarePacking 12 t c θ) : 39/10 < t
```

`IsUnitSquarePacking n t c θ` says that the `n` closed unit squares with centres `c i` and rotation angles `θ i`
all lie in `[0, t] × [0, t]` and have pairwise disjoint interiors. Please read the definitions in
[`SquarePacking/Defs.lean`](SquarePacking/Defs.lean), since they determine what the theorems mean.

## Layout

```
SquarePacking.lean                  imports everything
SquarePacking/Defs.lean             shared definitions
SquarePacking/FifteenSquares/       s(15) ≥ 4
SquarePacking/TwelveSquares/        s(12) > 39/10
Axioms.lean                         prints the axioms each theorem uses
```

To use it from another project, add to its `lakefile.toml`, then `import SquarePacking`:

```toml
[[require]]
name = "SquarePacking"
git = "https://github.com/porkboi/fifteen-squares-lean"
rev = "main"
```

## The proofs

**15 squares.** An unavoidable set of 14 points, the same points as in Theorem 4 (Figure 26) of Erich Friedman's
survey [*Packing Unit Squares in Squares*](https://www.combinatorics.org/ds7) (Electronic Journal of Combinatorics,
DS7; [web version](https://erich-friedman.github.io/papers/squares/squares.html)): every unit square inside the
4 × 4 square covers one of them (`unavoidable_points`). Scaling and pigeonhole then rule out 15 squares in any
smaller square. The survey also credits an earlier proof to S. El Moumni (1999).

**12 squares.** A computer-generated weighted-point certificate: integer weights on a grid of points such that every
unit square in the container collects at least 200, while the total is below 12 × 200. Coverage is checked over
slabs of rotation angles by a tree search evaluated in the kernel (`decide +kernel`). It was produced with an
AI-assisted harness (Claude) and reads like generated code. Internally it describes squares by a corner;
`unitSquare_eq_cornerSquare` translates to the shared definitions. We have not checked whether 39/10 improves on
the published lower bounds for `s(12)`. It does not prove `s(12) = 4`.

## Building

- Lean `v4.37.1` (`lean-toolchain`)
- Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, tag `v4.37.1` (`lakefile.toml`)

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
lake env leanchecker SquarePacking.TwelveSquares.Basic   # optional: replay through the kernel
```

`autoImplicit` and `relaxedAutoImplicit` are disabled. The proofs use no `sorry` and no `native_decide`, and each
theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
