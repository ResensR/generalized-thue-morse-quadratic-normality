import Std

/-!
# Contraction for an arbitrary schedule of signs

A path is a product acting on integer rows on the right. We enumerate all
binary choices with multiplicity. Clearing the probability denominator and
the contraction denominator gives an integral form of (6), valid for every
number k of pairs with 2k at most the number of negative signs.

Only the standard library is used.
-/

namespace TMContraction

abbrev Row := Int × Int

def norm (h : Row) : Nat := h.1.natAbs + h.2.natAbs

/-- A true entry in the schedule denotes a negative sign. -/
def coeff (negative : Bool) : Int := if negative then -2 else 2

def step (negative branch : Bool) (h : Row) : Row :=
  if branch then (h.1 + h.2, coeff negative * h.2)
  else (coeff negative * h.1, h.1 + h.2)

/-- The sum over the two equiprobable choices at one step. -/
theorem one_step_exact (a : Bool) (h : Row) :
    norm (step a false h) + norm (step a true h) =
    2 * (norm h + (h.1 + h.2).natAbs) := by
  cases a <;> simp [norm, step, coeff, Int.natAbs_mul] <;> omega

theorem one_step (a : Bool) (h : Row) :
    norm (step a false h) + norm (step a true h) ≤ 4 * norm h := by
  rw [one_step_exact]
  have ht := Int.natAbs_add_le h.1 h.2
  unfold norm
  omega

/-- A negative sign followed by either sign costs at most 12 rather than 16. -/
theorem two_steps (a : Bool) (h : Row) :
    norm (step a false (step true false h)) + norm (step a true (step true false h)) +
    (norm (step a false (step true true h)) + norm (step a true (step true true h))) ≤
    12 * norm h := by
  rw [one_step_exact, one_step_exact]
  have ht := Int.natAbs_add_le h.1 h.2
  simp only [norm, step, coeff, Bool.false_eq_true, ↓reduceIte]
  omega

/-- All products in a fixed schedule, as row maps in chronological order. -/
def paths : List Bool → List (Row → Row)
  | [] => [id]
  | a :: w => (paths w).map (fun f => f ∘ step a false) ++
              (paths w).map (fun f => f ∘ step a true)

theorem path_count (w : List Bool) : (paths w).length = 2 ^ w.length := by
  induction w with
  | nil => simp [paths]
  | cons a w ih =>
    simp only [paths, List.length_append, List.length_map, ih, List.length_cons,
      Nat.pow_succ]
    omega

def rowTotal (w : List Bool) (h : Row) : Nat :=
  ((paths w).map (fun f => norm (f h))).sum

@[simp] theorem rowTotal_nil (h : Row) : rowTotal [] h = norm h := by
  simp [rowTotal, paths]

theorem rowTotal_cons (a : Bool) (w : List Bool) (h : Row) :
    rowTotal (a :: w) h = rowTotal w (step a false h) + rowTotal w (step a true h) := by
  simp [rowTotal, paths, Function.comp_def]

theorem crude_bound (w : List Bool) (h : Row) :
    rowTotal w h ≤ 4 ^ w.length * norm h := by
  induction w generalizing h with
  | nil => simp
  | cons a w ih =>
    rw [rowTotal_cons, List.length_cons, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.add_le_add (ih _) (ih _))
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (one_step a h))

/-- Summing the four continuations after a paired step. -/
private theorem pair_bound (a : Bool) (w : List Bool) (h : Row) (k : Nat)
    (ih : ∀ z, 4 ^ k * rowTotal w z ≤ 3 ^ k * 4 ^ w.length * norm z) :
    4 ^ (k+1) * rowTotal (true :: a :: w) h ≤
    3 ^ (k+1) * 4 ^ (true :: a :: w).length * norm h := by
  have hp := Nat.add_le_add
    (Nat.add_le_add (ih (step a false (step true false h)))
      (ih (step a true (step true false h))))
    (Nat.add_le_add (ih (step a false (step true true h)))
      (ih (step a true (step true true h))))
  simp only [← Nat.mul_add] at hp
  have hb := Nat.le_trans hp (Nat.mul_le_mul_left _ (two_steps a h))
  simp only [rowTotal_cons, List.length_cons, Nat.pow_succ]
  rw [Nat.mul_comm (4^k) 4, Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left 4 hb)
  rw [show (12 : Nat) = 3 * 4 from rfl]
  exact Nat.le_of_eq (by ac_rfl)

/-- Exact row bound for every deterministic schedule. After division by 2^s,
this reads E ‖hG‖₁ ≤ 2^s (3/4)^k ‖h‖₁. -/
theorem row_bound (w : List Bool) (k : Nat) (hk : 2 * k ≤ w.count true) (h : Row) :
    4 ^ k * rowTotal w h ≤ 3 ^ k * 4 ^ w.length * norm h := by
  match w, k with
  | w, 0 => simpa using crude_bound w h
  | [], k+1 => simp at hk
  | [true], k+1 => simp at hk; omega
  | false :: w, k+1 =>
    have hk' : 2 * (k+1) ≤ w.count true := by simpa [List.count_cons] using hk
    have ih := row_bound w (k+1) hk'
    rw [rowTotal_cons, Nat.mul_add]
    apply Nat.le_trans (Nat.add_le_add (ih _) (ih _))
    rw [← Nat.mul_add, List.length_cons, Nat.pow_succ 4, ← Nat.mul_assoc,
      Nat.mul_assoc (_ * _) 4]
    exact Nat.mul_le_mul_left _ (one_step _ _)
  | true :: a :: w, k+1 =>
    have hk' : 2 * k ≤ w.count true := by
      cases a <;> simp at hk <;> omega
    exact pair_bound a w h k (row_bound w k hk')
termination_by w.length
decreasing_by all_goals simp <;> omega

theorem row_contraction (w : List Bool) (h : Row) :
    4 ^ (w.count true / 2) * rowTotal w h ≤
    3 ^ (w.count true / 2) * 4 ^ w.length * norm h :=
  row_bound w _ (by omega) h

/-! ## Adjugates and the inverse norm -/

/-- The determinant of the matrix with rows u and v. -/
def det (u v : Row) : Int := u.1 * v.2 - u.2 * v.1

theorem det_step (a branch : Bool) (u v : Row) :
    det (step a branch u) (step a branch v) = coeff a * det u v := by
  cases branch <;> simp [det, step] <;> grind

theorem det_path (w : List Bool) (f : Row → Row) (hf : f ∈ paths w) (u v : Row) :
    (det (f u) (f v)).natAbs = 2 ^ w.length * (det u v).natAbs := by
  induction w generalizing f u v with
  | nil =>
    simp [paths] at hf
    simp [hf]
  | cons a w ih =>
    have ha : (coeff a).natAbs = 2 := by cases a <;> rfl
    simp only [paths, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ <;>
      simp only [Function.comp_apply, ih g hg, det_step, Int.natAbs_mul, ha,
        List.length_cons, Nat.pow_succ, Nat.mul_assoc]

def e₁ : Row := (1, 0)
def e₂ : Row := (0, 1)

theorem det_denominator (w : List Bool) (f : Row → Row) (hf : f ∈ paths w) :
    (det (f e₁) (f e₂)).natAbs = 2 ^ w.length := by
  rw [det_path w f hf, show (det e₁ e₂).natAbs = 1 from rfl, Nat.mul_one]

/-- Infinity operator norm of the adjugate of the product represented by f. -/
def adjNorm (f : Row → Row) : Nat :=
  max (norm ((f e₂).2, -(f e₁).2)) (norm (-(f e₂).1, (f e₁).1))

private theorem adj_le (f : Row → Row) :
    adjNorm f ≤ norm (f e₁) + norm (f e₂) := by
  simp only [adjNorm, norm, Int.natAbs_neg]
  omega

private theorem adj_sum_le (fs : List (Row → Row)) :
    (fs.map adjNorm).sum ≤
    (fs.map (fun f => norm (f e₁))).sum + (fs.map (fun f => norm (f e₂))).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := adj_le f
    omega

/-- Both the number of paths and the absolute determinant on every path are
2^s. Thus dividing by 4^s gives the mean inverse norm. This is the integral
form of E ‖G⁻¹‖∞ ≤ 2 (3/4)^⌊n_s/2⌋. -/
theorem inverse_contraction (w : List Bool) :
    4 ^ (w.count true / 2) * ((paths w).map adjNorm).sum ≤
    2 * (3 ^ (w.count true / 2) * 4 ^ w.length) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (adj_sum_le (paths w)))
  change _ * (rowTotal w e₁ + rowTotal w e₂) ≤ _
  rw [Nat.mul_add]
  have h := Nat.add_le_add (row_contraction w e₁) (row_contraction w e₂)
  rw [show norm e₁ = 1 from rfl, show norm e₂ = 1 from rfl, Nat.mul_one] at h
  omega

end TMContraction
