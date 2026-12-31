# MathProofLibrary

A Lean 4 library with two parts:

- [`SquarePacking`](#squarepacking-lower-bounds-for-packing-unit-squares-in-a-square): lower bounds for packing unit
  squares in a square.
- [`Ramsey`](#ramsey-a-partial-result-on-r66--102): a partial result on the Ramsey number R(6,6).

## SquarePacking: lower bounds for packing unit squares in a square

`s(n)` is the side of the smallest square that holds `n` unit squares, each at any position and
rotation, with pairwise disjoint interiors.

| Result | Theorem | Status of `s(n)` | What's new |
|---|---|---|---|
| `s(15) ≥ 4` | `SquarePacking.Fifteen.fifteen_squares_lower_bound` | known: `s(15) = 4` | A Lean formalization; none existed before |
| `s(12) > 39/10` | `SquarePacking.Twelve.twelve_squares_gt_39_10` | open: conjectured `s(12) = 4` | A self-contained proof of a bound weaker than published ones |
| Point weights cannot prove `s(12) ≥ 4` | `SquarePacking.Twelve.point_cover_weight_ge_twelve` | limit on a proof method | A Lean proof at side 4; a stronger limit has been reported elsewhere |

Only lower bounds are formalized; no packing (upper bound) is constructed here.

### Theorems

```lean
theorem fifteen_squares_lower_bound (t : ℝ) (c : Fin 15 → ℝ × ℝ) (θ : Fin 15 → ℝ)
    (h : IsUnitSquarePacking 15 t c θ) : 4 ≤ t

theorem twelve_squares_gt_39_10 (t : ℝ) (c : Fin 12 → ℝ × ℝ) (θ : Fin 12 → ℝ)
    (h : IsUnitSquarePacking 12 t c θ) : 39/10 < t

theorem point_cover_weight_ge_twelve {ι : Type} [Fintype ι] (P : ι → ℝ × ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cov : ∀ (c : ℝ × ℝ) (θ : ℝ), unitSquare c θ ⊆ container 4 →
      1 ≤ ∑ n, (unitSquare c θ).indicator (fun _ => w n) (P n)) :
    12 ≤ ∑ n, w n
```

`IsUnitSquarePacking n t c θ` says that the `n` closed unit squares with centres `c i` and rotation angles `θ i`
all lie in `[0, t] × [0, t]` and have pairwise disjoint interiors. Please read the definitions in
[`SquarePacking/Defs.lean`](SquarePacking/Defs.lean), since they determine what the theorems mean.

## Ramsey: a partial result on R(6,6) > 102

```lean
theorem Ramsey.paley99_not_induced (G : SimpleGraph (Fin 102)) (f : Fin 101 → Fin 102)
    (hf : ∀ a b : Fin 101, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → f a = f b → a = b)
    (hG : ∀ a b : Fin 101, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → (G.Adj (f a) (f b) ↔ (a - b) ^ 50 = 1)) :
    ¬ (G.CliqueFree 6 ∧ G.IndepSetFree 6)
```

The Paley graph on 101 vertices joins `a` and `b` when `a - b` is a nonzero square mod 101, which is what
`(a - b) ^ 50 = 1` says in `Fin 101`. The theorem: a graph on 102 vertices with no 6-clique and no independent 6-set
cannot contain that graph, with vertices 0 and 1 removed, as an induced subgraph.

This rules out one way of building such a graph. It does not decide whether one exists, so it does not settle whether
R(6,6) > 102.

`Ramsey.paley99_any_two` is the same statement with any two distinct vertices `u`, `v` removed instead of 0 and 1:

```lean
theorem Ramsey.paley99_any_two (u v : Fin 101) (huv : u ≠ v) (G : SimpleGraph (Fin 102)) (f : Fin 101 → Fin 102)
    (hf : ∀ a b : Fin 101, a ≠ u → a ≠ v → b ≠ u → b ≠ v → f a = f b → a = b)
    (hG : ∀ a b : Fin 101, a ≠ u → a ≠ v → b ≠ u → b ≠ v → (G.Adj (f a) (f b) ↔ (a - b) ^ 50 = 1)) :
    ¬ (G.CliqueFree 6 ∧ G.IndepSetFree 6)
```

It follows from the first by the symmetries of the Paley graph (an affine change of variable, with a complement when
`v - u` is not a square), so it adds convenience more than new mathematics. A web search found no published statement
of either; that search was brief.

The same file has the weaker exclusions it builds on (`paley101_not_induced`, `paley100_not_induced`). The proof was
produced with the same AI-assisted harness, reads like generated code, and evaluates its certificates in the kernel.
It was compiled with Lean `lean-4.37.1` on [AXLE](https://axle.axiommath.ai/), where
`#print axioms` reports `propext`, `Classical.choice` and `Quot.sound`. It has not been built locally with `lake` or
replayed with `leanchecker`.

## Layout

```
SquarePacking.lean                  imports everything
SquarePacking/Defs.lean             shared definitions
SquarePacking/FifteenSquares/       s(15) ≥ 4
SquarePacking/TwelveSquares/        s(12) > 39/10, and the limit on point weights
Ramsey.lean                         imports Ramsey/
Ramsey/Paley.lean                   excludes a family of 102-vertex graphs
Axioms.lean                         prints the axioms each theorem uses
```

To use either part from another project, add to its `lakefile.toml`, then `import SquarePacking` or `import Ramsey`:

```toml
[[require]]
name = "SquarePacking"
git = "https://github.com/porkboi/MathProofLibrary"
rev = "main"
```

## The square packing proofs

**15 squares.** An unavoidable set of 14 points, the same points as in Theorem 4 (Figure 26) of Erich Friedman's
survey [*Packing Unit Squares in Squares*](https://www.combinatorics.org/ds7) (Electronic Journal of Combinatorics,
DS7; [web version](https://erich-friedman.github.io/papers/squares/squares.html)): every unit square inside the
4 × 4 square covers one of them (`unavoidable_points`). Scaling and pigeonhole then rule out 15 squares in any
smaller square. The survey also credits an earlier proof to S. El Moumni (1999).

**12 squares.** A computer-generated weighted-point certificate: integer weights on a grid of points such that every
unit square in the container collects at least 200, while the total is below 12 × 200. Coverage is checked over
slabs of rotation angles by a tree search evaluated in the kernel (`decide +kernel`). It was produced with an
AI-assisted harness (Claude) and reads like generated code. Internally it describes squares by a corner;
`unitSquare_eq_cornerSquare` translates to the shared definitions. It does not improve on published lower bounds:
[The Squares Project](https://squaremath.org/cases/12.html) records computer-assisted bounds up to 3.9716, and a Lean
proof of 15680/3951 that it has not built itself. It does not prove `s(12) = 4`.

**Limit on point weights.** For any finite set of points there are twelve unit squares in the 4 × 4 square, four
slightly tilted, with no point in two of them (`points_not_shared`). They may overlap elsewhere, so they are not a
packing. It follows that weights giving every unit square at least 1 total at least 12
(`point_cover_weight_ge_twelve`), so the argument used for 15 squares cannot reach 4 for 12. This says nothing about
other methods, or about whether `s(12) = 4`. A
[README in jlevy/squares](https://github.com/jlevy/squares/blob/main/packing/resources/web/squarepacker-s12-lower-bound-2026-10-02/s12-lower-bound/README.md)
credits Daniel with a stronger statement, that no such weights exist at any side of 3.99 or more. The Lean proof here
was produced with the same AI-assisted harness.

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
