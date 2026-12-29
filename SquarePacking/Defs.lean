import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.OrderClosed

/-! # Packing unit squares in a square: the definitions every theorem here is stated with -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePacking

/-- The closed unit square with centre `c`, rotated by `θ`. -/
noncomputable def unitSquare (c : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ =>
    (c.1 + (p.1 * Real.cos θ - p.2 * Real.sin θ),
     c.2 + (p.1 * Real.sin θ + p.2 * Real.cos θ))) ''
    (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (-(1 / 2) : ℝ) (1 / 2))

/-- The closed square `[0, t] × [0, t]`. -/
def container (t : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t

/-- `n` unit squares lie in `[0, t]²` and have pairwise disjoint interiors. -/
def IsUnitSquarePacking (n : ℕ) (t : ℝ) (c : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) : Prop :=
  (∀ i, unitSquare (c i) (θ i) ⊆ container t) ∧
    ∀ i j, i ≠ j →
      Disjoint (interior (unitSquare (c i) (θ i))) (interior (unitSquare (c j) (θ j)))

end SquarePacking
