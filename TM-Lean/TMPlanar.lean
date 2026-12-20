import TMProduct
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Real representatives and half-open boxes for the periodic points. -/
noncomputable section
namespace TMPlanar

def pt (b : ℕ) (ε : ℕ → Bool) (k j : ℕ) : ℝ × ℝ :=
  let x := (b:ℝ)^j * (TMProduct.L b ε k : ℝ)^2 / ((TMProduct.X b k : ℝ)-1)^2
  (x, ((TMProduct.X b k:ℝ)-2)*x)

def box (D : ℕ) (p : ℝ × ℝ) : ℕ × ℕ :=
  (⌊(D:ℝ)*Int.fract p.1⌋₊, ⌊(D:ℝ)*Int.fract p.2⌋₊)

end TMPlanar
