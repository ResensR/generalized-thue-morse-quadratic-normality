import TMError
import TMCrossing

/-!
# Periodic lift at a single level, §§3 and 5.2

Here D = b^M, r = b^(M-j) and L is the signed prefix. The two
coordinates of z share denominator (D-1)^2. All arithmetic is over the
integers, including the witnesses for changes of torus representatives.
The false sign means copy, the true sign means complement. Branches
false and true correspond to A and B respectively.
-/

namespace TMLiftStep
open TMKernel (Col step)
open TMError (add scale norm)

def den (D : Int) : Int := (D-1)^2

def z (D L r : Int) : Col := (r*L^2, r*(D-2)*L^2)

def nextL (neg : Bool) (D L : Int) : Int := (if neg then D-1 else D+1)*L

def nextR (c : Bool) (D r : Int) : Int := if c then r else D*r

def error (neg c : Bool) (D L r : Int) : Col :=
  if neg then scale (r*L^2) (if c then (-4*D,-4*D-8) else (8*D+4,4))
  else (0,0)

def carry (neg c : Bool) (D L r : Int) : Col :=
  (0, r*L^2*(if c then 1 else if neg then D-2 else D+2))

theorem den_sq (D : Int) : den (D^2) = den D * (D+1)^2 := by
  unfold den
  grind

@[simp] theorem error_copy (c : Bool) (D L r : Int) : error false c D L r = (0,0) := rfl

/-- Exact identity in both coordinates, including the full multiple of
the new denominator. No size or divisibility hypotheses are needed. -/
theorem lift_exact (neg c : Bool) (D L r : Int) :
    z (D^2) (nextL neg D L) (nextR c D r) =
      add (add (scale ((D+1)^2) (step neg c (z D L r))) (error neg c D L r))
        (scale (den (D^2)) (carry neg c D L r)) := by
  cases neg <;> cases c <;>
    simp [z, nextL, nextR, error, carry, den, add, scale, step] <;> grind

theorem lift_step (neg c : Bool) (D L r : Int) :
    TMCrossing.Cong (den (D^2))
      (add (scale ((D+1)^2) (step neg c (z D L r))) (error neg c D L r))
      (z (D^2) (nextL neg D L) (nextR c D r)) := by
  rw [lift_exact]
  generalize add _ (error neg c D L r) = p
  generalize carry neg c D L r = q
  refine ⟨⟨-q.1, ?_⟩, ⟨-q.2, ?_⟩⟩ <;> simp [add, scale] <;> grind

theorem nextL_bounds (neg : Bool) {D L : Int}
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1) :
    0 ≤ nextL neg D L ∧ nextL neg D L ≤ D^2-1 := by
  have lo : 0 ≤ (if neg then D-1 else D+1) := by split <;> omega
  have hi : (if neg then D-1 else D+1) ≤ D+1 := by split <;> omega
  unfold nextL
  refine ⟨Int.mul_nonneg lo h0, ?_⟩
  rw [show D^2-1 = (D+1)*(D-1) by grind]
  exact Int.mul_le_mul hi hL h0 (by omega)

theorem nextD_bound {D : Int} (hD : 2 ≤ D) : 2 ≤ D^2 := by
  have h := Int.mul_le_mul hD hD (by decide) (by omega)
  rw [show D^2 = D*D by grind]
  omega

theorem nextR_bounds (c : Bool) {D r R : Int}
    (hD : 2 ≤ D) (hr : 0 ≤ r) (hRr : R*r ≤ D) :
    0 ≤ nextR c D r ∧ R * nextR c D r ≤ D^2 := by
  have h := Int.mul_le_mul_of_nonneg_left hRr (by omega : 0 ≤ D)
  rw [show D^2 = D*D by grind]
  cases c
  · exact ⟨Int.mul_nonneg (by omega) hr, by rw [nextR]; simp; rwa [Int.mul_left_comm]⟩
  · exact ⟨hr, Int.le_trans hRr (by
      have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ D) (by omega : 0 ≤ D)
      simpa using this)⟩

private theorem bound_coeff (c : Bool) {D : Int} (hD : 2 ≤ D) :
    (norm (if c then (-4*D,-4*D-8) else (8*D+4,4)) : Int) ≤ 8*D+4 := by
  cases c <;> simp [norm] <;> omega

private theorem polynomial_bound {D : Int} (hD : 2 ≤ D) :
    D*(8*D+4) ≤ 8*(D+1)^2 := by
  have h : 8*(D+1)^2 = D*(8*D+4) + (12*D+8) := by grind
  omega

/-- A uniform bound for one local discrepancy. For a copy the
discrepancy vanishes exactly, including at small indices. -/
theorem error_bound (neg c : Bool) {D L r R : Int}
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1)
    (hr : 0 ≤ r) (hR : 1 ≤ R) (hRr : R*r ≤ D) :
    R*(norm (error neg c D L r) : Int) ≤ 8*den (D^2) := by
  have hD0 : 0 ≤ D := by omega
  have hL2 : 0 ≤ L^2 := Int.pow_nonneg h0
  have hd : 0 ≤ den D := Int.pow_nonneg (by omega : 0 ≤ D-1)
  have h2 : L^2 ≤ den D := by
    rw [den, show L^2 = L*L by grind, show (D-1)^2 = (D-1)*(D-1) by grind]
    exact Int.mul_le_mul hL hL h0 (by omega)
  rw [den_sq]
  cases neg with
  | false =>
    have h := Int.mul_nonneg hd (Int.pow_nonneg (m:=2) (by omega : 0 ≤ D+1))
    simp [norm]
    omega
  | true =>
    let a := (norm (if c then (-4*D,-4*D-8) else (8*D+4,4)) : Int)
    have ha : 0 ≤ a := Int.natCast_nonneg _
    have ha' : a ≤ 8*D+4 := bound_coeff c hD
    have hf := Int.mul_le_mul hRr ha' ha hD0
    have he := Int.mul_le_mul (Int.le_trans hf (polynomial_bound hD))
      h2 hL2 (Int.le_trans (Int.mul_nonneg (Int.mul_nonneg (by omega) hr) ha)
        (Int.le_trans hf (polynomial_bound hD)))
    simp only [error, ↓reduceIte, TMError.norm_scale, Int.natCast_mul,
      Int.natAbs_of_nonneg (Int.mul_nonneg hr hL2)]
    change R*(r*L^2*a) ≤ _
    rw [show R*(r*L^2*a) = R*r*a*L^2 by ac_rfl,
      show 8*(den D * (D+1)^2) = 8*(D+1)^2*den D by ac_rfl]
    exact he

end TMLiftStep
