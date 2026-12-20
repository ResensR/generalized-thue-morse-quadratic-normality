import TMLowRead
import TMLowForm

/-! Inverse-limit specification. Coherence means a compatible residue at every
precision. Multiplication by D is performed before reduction, also for nonunits. -/
namespace TMLowBase
open TMLowForm

def Image (b : ℕ) (ε : ℕ → Bool) (A B C D : ℤ) (z : ℕ → ℤ) : Prop :=
  TMLowRead.Coherent b z ∧ ∀ n : ℕ,
    (b:ℤ)^n ∣ D*z n - (A*raw b ε n^2 + B*raw b ε n + C)

end TMLowBase
