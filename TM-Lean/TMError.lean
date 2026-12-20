import TMCompat

/-!
# Backward error propagation in §5.2

Coordinates are integer numerators with a common denominator. The entry w[i]
is the factor M_(i+1) and δ i is its local error, with indices starting at zero.
The recurrence is M_(i+1) E_(i+1) = E_i + δ_i on the lifts, not merely modulo
the denominator. All norm estimates are on the lifts. The corrected orbit
y_i = x_i + E_i is exact modulo the denominator.

The determinant and adjugate use precisely the path convention of TMCompat.
-/

namespace TMError
open TMGeometry TMCompat

def add (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
def sub (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)
def scale (a : Int) (p : Point) : Point := (a*p.1, a*p.2)
def norm (p : Point) : Nat := max p.1.natAbs p.2.natAbs

theorem norm_scale (a : Int) (p : Point) :
    norm (scale a p) = a.natAbs * norm p := by
  simp only [norm, scale, Int.natAbs_mul]
  rcases Nat.le_total p.1.natAbs p.2.natAbs with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left _ h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_left _ h)]

theorem norm_add (p q : Point) : norm (add p q) ≤ norm p + norm q := by
  have := Int.natAbs_add_le p.1 q.1
  have := Int.natAbs_add_le p.2 q.2
  simp only [add, norm]
  omega

theorem step_scale (s c : Bool) (a : Int) (p : Point) :
    TMKernel.step s c (scale a p) = scale a (TMKernel.step s c p) := by
  cases c <;> simp [scale, TMKernel.step] <;> grind

theorem step_add (s c : Bool) (p q : Point) :
    TMKernel.step s c (add p q) = add (TMKernel.step s c p) (TMKernel.step s c q) := by
  cases c <;> simp [add, TMKernel.step] <;> grind

theorem step_sub (s c : Bool) (p q : Point) :
    TMKernel.step s c (sub p q) = sub (TMKernel.step s c p) (TMKernel.step s c q) := by
  cases c <;> simp [sub, TMKernel.step] <;> grind

/-- Each one-step inverse has infinity norm at most one. -/
theorem step_noncontracting (s c : Bool) (p : Point) :
    norm p ≤ norm (TMKernel.step s c p) := by
  cases s <;> cases c <;> simp [norm, TMKernel.step] <;> omega

/-- Twice the inverse of one matrix, an integral map for either sign. -/
def pre (s c : Bool) (p : Point) : Point :=
  if c then (2*p.1, if s then p.1-p.2 else p.2-p.1)
  else (if s then p.2-p.1 else p.1-p.2, 2*p.2)

theorem step_pre (s c : Bool) (p : Point) :
    TMKernel.step s c (pre s c p) = scale 2 p := by
  cases s <;> cases c <;> simp [pre, TMKernel.step, scale] <;> omega

def back (w : Word) (p : Point) : Point :=
  w.foldl (fun q a => pre a.1 a.2 q) p

theorem back_snoc (w : Word) (s c : Bool) (p : Point) :
    back (w ++ [(s,c)]) p = pre s c (back w p) := by
  simp [back, List.foldl_append]

theorem back_correct (w : Word) (p : Point) :
    cols w (back w p) = scale ((2:Int)^w.length) p := by
  induction w generalizing p with
  | nil => simp [back, cols, scale]
  | cons a w ih =>
    obtain ⟨s,c⟩ := a
    change TMKernel.step s c (cols w (back w (pre s c p))) = _
    rw [ih, step_scale, step_pre, List.length_cons, Int.pow_succ]
    simp only [scale, Prod.mk.injEq]
    grind

def adj (w : Word) := TMContraction.adjNorm (rows w.reverse)

private theorem coord_bound (a b x y : Int) :
    (a*x-b*y).natAbs ≤ (a.natAbs+b.natAbs) * max x.natAbs y.natAbs := by
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
    (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

private theorem matrix_bound (M : Matrix) (p : Point) :
    (M.a*M.d - M.b*M.c).natAbs * norm p ≤
    max (M.d.natAbs + M.b.natAbs) (M.a.natAbs + M.c.natAbs) * norm (actCol M p) := by
  let z := actCol M p
  have h₁ := coord_bound M.d M.b z.1 z.2
  have h₂ := coord_bound M.a M.c z.2 z.1
  rw [show M.d*z.1-M.b*z.2 = (M.a*M.d-M.b*M.c)*p.1 by
      simp [z,actCol]; grind, Int.natAbs_mul] at h₁
  rw [show M.a*z.2-M.c*z.1 = (M.a*M.d-M.b*M.c)*p.2 by
      simp [z,actCol]; grind, Int.natAbs_mul, Nat.max_comm] at h₂
  unfold norm
  rcases Nat.le_total p.1.natAbs p.2.natAbs with h | h
  · rw [Nat.max_eq_right h]
    exact Nat.le_trans h₂ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  · rw [Nat.max_eq_left h]
    exact Nat.le_trans h₁ (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))

theorem product_bound (w : Word) (p : Point) :
    2^w.length * norm p ≤ adj w * norm (cols w p) := by
  have hd := product_det w
  simp [TMContraction.det, actRow] at hd
  rw [← hd, col_correct]
  simp only [adj, TMContraction.adjNorm, row_correct, TMContraction.e₁,
    TMContraction.e₂, TMContraction.norm, actRow, Int.natAbs_neg,
    Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  simpa only [Nat.add_comm (matrices w).c.natAbs (matrices w).a.natAbs] using
    matrix_bound (matrices w) p

theorem back_bound (w : Word) (p : Point) :
    norm (back w p) ≤ adj w * norm p := by
  have h := product_bound w (back w p)
  rw [back_correct, norm_scale, Int.natAbs_pow, show (2:Int).natAbs = 2 from rfl,
    Nat.mul_left_comm (adj w)] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

/-! ## Backward error estimate -/

def Recurrence (w : Word) (E δ : Nat → Point) : Prop :=
  ∀ i (hi : i < w.length), TMKernel.step w[i].1 w[i].2 (E (i+1)) = add (E i) (δ i)

def LocalBound (w : Word) (δ : Nat → Point) (d : Nat) : Prop :=
  ∀ i (hi : i < w.length), norm (δ i) ≤ if w[i].1 then d else 0

def negatives (w : Word) (i : Nat) : Nat := ((w.take i).map Prod.fst).count true

theorem negatives_succ (w : Word) (i : Nat) (hi : i < w.length) :
    negatives w (i+1) = negatives w i + if w[i].1 then 1 else 0 := by
  simp only [negatives, List.take_succ_eq_append_getElem hi, List.map_append,
    List.map_cons, List.map_nil, List.count_append]
  cases w[i].1 <;> simp

/-- Remove the unperturbed term at a common integral scale. -/
def residual (w : Word) (E : Nat → Point) (j : Nat) : Point :=
  sub (scale ((2:Int)^j) (E j)) (back (w.take j) (E 0))

theorem residual_step {w : Word} {E δ : Nat → Point} (hr : Recurrence w E δ)
    (i : Nat) (hi : i < w.length) :
    TMKernel.step w[i].1 w[i].2 (residual w E (i+1)) =
      add (scale 2 (residual w E i)) (scale ((2:Int)^(i+1)) (δ i)) := by
  unfold residual
  rw [List.take_succ_eq_append_getElem hi, step_sub, step_scale, hr i hi]
  have hb : back (w.take i ++ [w[i]]) (E 0) =
      pre w[i].1 w[i].2 (back (w.take i) (E 0)) :=
    back_snoc _ _ _ _
  rw [hb, step_pre, Int.pow_succ]
  simp only [add, sub, scale, Prod.mk.injEq]
  grind

theorem residual_bound {w : Word} {E δ : Nat → Point} {d : Nat}
    (hr : Recurrence w E δ) (hd : LocalBound w δ d) (j : Nat) (hj : j ≤ w.length) :
    norm (residual w E j) ≤ 2^j * (negatives w j * d) := by
  induction j with
  | zero => simp [residual, sub, scale, norm, back]
  | succ i ih =>
    have hi : i < w.length := hj
    apply Nat.le_trans (step_noncontracting w[i].1 w[i].2 _)
    rw [residual_step hr i hi]
    apply Nat.le_trans (norm_add _ _)
    rw [norm_scale, norm_scale, Int.natAbs_pow, show (2:Int).natAbs = 2 from rfl]
    have hb := Nat.add_le_add (Nat.mul_le_mul_left 2 (ih (by omega)))
      (Nat.mul_le_mul_left (2^(i+1)) (hd i hi))
    apply Nat.le_trans hb
    rw [negatives_succ w i hi, Nat.add_mul, Nat.mul_add, Nat.pow_succ 2 i,
      ← Nat.mul_assoc 2, Nat.mul_comm 2 (2^i)]
    cases w[i].1 <;> simp

/-- Equation (10), first inequality with the determinant denominator cleared.
The schedule, error inputs and index within the schedule are arbitrary. -/
theorem error_bound {w : Word} {E δ : Nat → Point} {d : Nat}
    (hr : Recurrence w E δ) (hd : LocalBound w δ d) (j : Nat) (hj : j ≤ w.length) :
    2^j * norm (E j) ≤ adj (w.take j) * norm (E 0) + 2^j * (negatives w j * d) := by
  have h := norm_add (back (w.take j) (E 0)) (residual w E j)
  have eq : add (back (w.take j) (E 0)) (residual w E j) = scale ((2:Int)^j) (E j) := by
    simp only [add, residual, sub, scale, Prod.mk.injEq]
    constructor <;> omega
  rw [eq, norm_scale, Int.natAbs_pow, show (2:Int).natAbs = 2 from rfl] at h
  exact Nat.le_trans h (Nat.add_le_add (back_bound _ _) (residual_bound hr hd j hj))

/-- Equation (10) at rounding scale 2^(W+1). The initial-error term
is at most D/8 and the accumulated perturbation at most D/16. -/
theorem rounding_radius {w : Word} {E δ : Nat → Point} {d D : Nat}
    (hr : Recurrence w E δ) (hd : LocalBound w δ d) (j : Nat) (hj : j ≤ w.length)
    (hprefix : 8 * (adj (w.take j) * norm (E 0)) ≤ 2^j * D)
    (hbudget : 16 * (negatives w j * d) ≤ D) :
    16 * norm (E j) ≤ 3 * D := by
  have he := error_bound hr hd j hj
  have hn := Nat.mul_le_mul_left (2^j) hbudget
  rw [Nat.mul_left_comm] at hn
  apply Nat.le_of_mul_le_mul_left (c := 2^j) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm, Nat.mul_left_comm (2^j) 3]
  omega

/-! ## Existence after a common denominator change -/

/-- This recursion uses denominator 2^i times the input denominator at i. -/
def numerator (w : Word) (p : Point) (δ : Nat → Point) : Nat → Point
  | 0 => p
  | i+1 =>
    let a := w[i]?.getD (false, false)
    pre a.1 a.2 (add (numerator w p δ i) (scale ((2:Int)^i) (δ i)))

/-- Extend every denominator to the same one, multiplying the original
denominator by 2^length. No integrality assumption on an inverse is needed. -/
def liftErrors (w : Word) (p : Point) (δ : Nat → Point) (i : Nat) : Point :=
  scale ((2:Int)^(w.length-i)) (numerator w p δ i)

theorem lift_initial (w : Word) (p : Point) (δ : Nat → Point) :
    liftErrors w p δ 0 = scale ((2:Int)^w.length) p := by
  simp [liftErrors, numerator]

theorem lift_recurrence (w : Word) (p : Point) (δ : Nat → Point) :
    Recurrence w (liftErrors w p δ) (fun i => scale ((2:Int)^w.length) (δ i)) := by
  intro i hi
  simp only [liftErrors, numerator, List.getElem?_eq_getElem hi, Option.getD_some,
    step_scale, step_pre]
  have he : (2:Int)^(w.length-(i+1))*2 = (2:Int)^(w.length-i) := by
    rw [← Int.pow_succ, show (w.length-(i+1)).succ = w.length-i by omega]
  have hf : (2:Int)^(w.length-i)*(2:Int)^i = (2:Int)^w.length := by
    rw [← Int.pow_add, Nat.sub_add_cancel (by omega)]
  simp only [scale, add, Prod.mk.injEq, ← Int.mul_assoc, he]
  constructor <;> rw [Int.mul_add, ← Int.mul_assoc, hf]

theorem lift_local {w : Word} {δ : Nat → Point} {d : Nat} (hd : LocalBound w δ d) :
    LocalBound w (fun i => scale ((2:Int)^w.length) (δ i)) (2^w.length * d) := by
  intro i hi
  rw [norm_scale, Int.natAbs_pow, show (2:Int).natAbs = 2 from rfl]
  have h := Nat.mul_le_mul_left (2^w.length) (hd i hi)
  cases hc : w[i].1 <;> simpa [hc] using h

/-! ## Exact orbit and the strict threshold for the crossing argument -/

def Cong (N : Int) (p q : Point) : Prop := N ∣ p.1-q.1 ∧ N ∣ p.2-q.2

def corrected (x E : Nat → Point) (i : Nat) := add (x i) (E i)

theorem y_step {N : Int} {s c : Bool} {x x' e e' d : Point}
    (hx : Cong N (add (TMKernel.step s c x') d) x)
    (he : TMKernel.step s c e' = add e d) :
    Cong N (TMKernel.step s c (add x' e')) (add x e) := by
  rw [step_add, he]
  unfold Cong add at *
  have h (a b c d : Int) : a+(b+c)-(d+b) = a+c-d := by omega
  simpa only [h] using hx

theorem corrected_step {w : Word} {x E δ : Nat → Point} {N : Int}
    (hr : Recurrence w E δ)
    (hx : ∀ i (hi : i < w.length),
      Cong N (add (TMKernel.step w[i].1 w[i].2 (x (i+1))) (δ i)) (x i))
    (i : Nat) (hi : i < w.length) :
    Cong N (TMKernel.step w[i].1 w[i].2 (corrected x E (i+1))) (corrected x E i) :=
  y_step (hx i hi) (hr i hi)

/-- Strict coordinate certificate as used by the first-crossing test. -/
theorem near_corrected (N D : Int) (hD : 0 < D) (x e : Point)
    (he : 16 * norm e ≤ 3 * D.natAbs) :
    ∃ u : Point, Cong N u (add x e) ∧
      (-D < 4*(x.1-u.1) ∧ 4*(x.1-u.1) < D ∧
       -D < 4*(x.2-u.2) ∧ 4*(x.2-u.2) < D) := by
  refine ⟨add x e, by simp [Cong], ?_⟩
  simp only [norm] at he
  simp only [add]
  omega

end TMError
