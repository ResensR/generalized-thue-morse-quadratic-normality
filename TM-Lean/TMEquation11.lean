import TMFine
import TMRaw

/-!
§5.2, explicit version of (11), proved by integer arithmetic.

m is any positive denominator. The schedule s is in matrix product order.
For every branch word w of length s.length, the observation X j (w.drop j)
is the numerator at index j. Only suffix dependence is imposed. The input
is X s.length [], the output X 0 w. Count is over all 2^s.length words.
-/
namespace TMEquation11
open TMSelector TMPositiveRun TMRaw TMLevels TMBudget TMFine

/-- Sharp finite form: with n negatives, W = max V (n/16), the
exception has input distance < 2^(-W-3) to the depth V grid. -/
theorem finite_bound {s : Word} {m d V : Nat} {X : Obs}
    (hm : 0 < m) (h : Local s m d X)
    (small : 2^(max V (level s s.length / 16)+5) * (level s s.length*d) ≤ m)
    (far : ¬closeGrid V (rise (16*V) (level s s.length)) m (X s.length [])) :
    2^(V+1) * count s.length (collide m V X) ≤ (16*V+42)*2^s.length := by
  apply collision hm h
  · unfold grade rise
    rw [show V+(level s s.length-16*V)/16=max V (level s s.length / 16) by omega]
    exact small
  · exact fun hc => far (grid_close s V m X hm hc)

/-- Coarse grid of depth V, closed radius 2^(-R), independent of the path. -/
def nearGrid (V R m : Nat) (x : TMKernel.Col) :=
  ∃ p : TMKernel.Col, 2^R * TMError.norm (TMError.sub (TMError.scale ((2:Int)^V) x)
      (TMError.scale (m:Int) p)) ≤ 2^V*m

theorem grid_inclusion {N n V m : Nat} {x : TMKernel.Col}
    (half : N ≤ 2*n) (h : closeGrid V (rise (16*V) n) m x) :
    nearGrid V (N/32) m x := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_⟩
  have hu : N/32 ≤ V+(rise (16*V) n+3) := by unfold rise; omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hu))
  rw [Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt hp)

theorem count_all (n : Nat) (E : Ev) : count n E ≤ 2^n := by
  have h : 1 * count n E ≤ 1 * 2^n := by
    apply total_budget
    intro w _
    by_cases he : E w <;> simp [indicator,he]
  simpa using h

/-- Take L = V+4. Assume the outer negative count n belongs to [N/2,N],
N ≥ 32(V+1), and each negative-step error is at most 2^(-2N).
The normalized bound is (16 V + 42)/2^(V+1) plus the deterministic
indicator of input distance at most 2^(-floor(N/32)) from Γ_V. -/
theorem equation11 {s : Word} {m d V N : Nat} {X : Obs}
    (hm : 0 < m) (h : Local s m d X)
    (half : N ≤ 2*level s s.length) (upper : level s s.length ≤ N)
    (large : 32*(V+1) ≤ N) (small : 2^(2*N)*d ≤ m) :
    2^(V+1) * count s.length (collide m V X) ≤
      ((16*V+42) + 2^(V+1)*indicator (nearGrid V (N/32) m (X s.length [])))*2^s.length := by
  by_cases hg : nearGrid V (N/32) m (X s.length [])
  · rw [indicator_of_true hg,Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (count_all _ _))
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · rw [indicator_of_false hg,Nat.mul_zero,Nat.add_zero]
    apply collision hm h (eventually_small upper large small)
    exact fun hc => hg (grid_inclusion half (grid_close s V m X hm hc))

end TMEquation11
