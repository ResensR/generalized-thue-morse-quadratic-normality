import TMError

/-!
# The fixed-prefix step of the Markov argument in §5.2

The schedule and coin word use matrix-product order. The sum identity
below identifies the list of row maps from TMContraction with the
path-counting convention in TMSelector, preserving multiplicity.
-/

namespace TMMarkov
open TMSelector TMError TMGeometry

/-- Prepending a coin is an alternative to appending one in the recursion
for the fair binary sum. -/
theorem total_head (n : Nat) (f : List Bool → Nat) :
    total (n+1) f =
      total n (fun w => f (false :: w)) + total n (fun w => f (true :: w)) := by
  induction n generalizing f with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, ih, total, total]
    simp only [List.cons_append]
    omega

theorem path_sum (s : List Bool) (cost : (Point → Point) → Nat) :
    total s.length (fun w => cost (rows (s.zip w).reverse)) =
    ((TMContraction.paths s).map cost).sum := by
  induction s generalizing cost with
  | nil =>
    simp [total, TMContraction.paths]
    rfl
  | cons a s ih =>
    have lift (b : Bool) (w : List Bool) :
        rows (((a :: s).zip (b :: w)).reverse) =
        rows (s.zip w).reverse ∘ TMContraction.step a b := by
      funext p
      simp only [List.zip_cons_cons, List.reverse_cons, TMCompat.rows_append]
      rfl
    rw [List.length_cons, total_head]
    simp only [lift, TMContraction.paths, List.map_append, List.sum_append, List.map_map]
    rw [ih (fun f => cost (f ∘ TMContraction.step a false)),
        ih (fun f => cost (f ∘ TMContraction.step a true))]
    rfl

theorem total_scale (n a : Nat) (f : List Bool → Nat) :
    total n (fun w => a * f w) = a * total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [total, total, Nat.mul_add]
    rw [ih (fun w => f (w ++ [false])), ih (fun w => f (w ++ [true]))]

/-- No independence hypotheses on the nonnegative cost are needed. -/
theorem markov (n D C : Nat) (cost : List Bool → Nat) :
    D * count n (fun w => D < C * cost w) ≤ C * total n cost := by
  rw [count, ← total_scale, ← total_scale]
  apply total_mono
  intro w _
  by_cases h : D < C * cost w
  · rw [indicator_of_true h, Nat.mul_one]
    exact Nat.le_of_lt h
  · rw [indicator_of_false h, Nat.mul_zero]
    exact Nat.zero_le _

/-- A fixed schedule of length j. By the product determinant lemma, the
event on the left is ‖P_j⁻¹‖∞ > 2^(-r). All denominators are cleared. -/
theorem fixed_prefix (s : List Bool) (r : Nat) :
    4^(s.count true / 2) *
      count s.length (fun w => 2^s.length < 2^r * adj (s.zip w)) ≤
    2^r * (2 * (3^(s.count true / 2) * 2^s.length)) := by
  have hm := markov s.length (2^s.length) (2^r) (fun w => adj (s.zip w))
  unfold adj at hm
  rw [path_sum s TMContraction.adjNorm] at hm
  have hi := TMContraction.inverse_contraction s
  have hh := Nat.mul_le_mul_left (4^(s.count true / 2)) hm
  rw [Nat.mul_left_comm (4^_) (2^s.length), Nat.mul_left_comm (4^_) (2^r)] at hh
  apply Nat.le_of_mul_le_mul_left (c := 2^s.length) _ (Nat.pow_pos (by decide))
  apply Nat.le_trans hh
  apply Nat.le_trans (Nat.mul_le_mul_left (2^r) hi)
  rw [show (4 : Nat)^s.length = 2^s.length * 2^s.length by
    change (2*2 : Nat)^s.length = _
    rw [Nat.mul_pow]]
  exact Nat.le_of_eq (by ac_rfl)

/-- One more factor never increases adjugate norm divided by absolute
determinant. This includes either sign and either branch. -/
theorem adj_snoc (u : TMGeometry.Word) (s b : Bool) :
    adj (u ++ [(s,b)]) ≤ 2 * adj u := by
  have e (p : Point) : rows (u ++ [(s,b)]).reverse p =
      rowStep s b (rows u.reverse p) := by
    rw [List.reverse_append, TMCompat.rows_append]
    rfl
  unfold adj
  rw [funext e]
  simp only [TMContraction.adjNorm, TMContraction.norm, Int.natAbs_neg]
  generalize rows u.reverse TMContraction.e₁ = x
  generalize rows u.reverse TMContraction.e₂ = y
  have h₁ := Int.natAbs_add_le x.1 x.2
  have h₂ := Int.natAbs_add_le y.1 y.2
  cases s <;> cases b <;> simp [rowStep, coeff, Int.natAbs_mul] <;> omega

end TMMarkov
