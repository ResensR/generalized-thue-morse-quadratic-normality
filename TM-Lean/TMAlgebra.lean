import Std

/-!
# Algebraic lemmas for the Thue–Morse manuscript, §§3, 4.3 and 5.1

These are identities over any commutative ring, in Lean's standard library.
They do not assume primality, analytic convergence or a numerical cutoff.
All powers with variable exponent have natural exponents.
-/

namespace TMAlgebra

open Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R]

/-! ## §3. The periodic lift -/

/-- Geometric sum for t copies of a word with radix D. -/
def copies (D : R) : Nat → R
  | 0 => 0
  | t+1 => copies D t * D + 1

theorem geometric (D : R) (t : Nat) :
    copies D t * (D - 1) = D^t - 1 := by
  induction t with
  | zero => rw [copies, Semiring.pow_zero]; grind
  | succ t ih => rw [copies, Semiring.pow_succ]; grind

/-- Equality of the periodic square before and after copying, with the
denominators cleared. In the real application D > 1 and t > 0. -/
theorem periodic_square (D L : R) (t : Nat) :
    (L * copies D t)^2 * (D - 1)^2 = L^2 * (D^t - 1)^2 := by
  rw [← geometric]
  grind

theorem power_linear (D : R) (h : (D-1)^2 = 0) (n : Nat) :
    D^n = 1 + (n : R) * (D-1) := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.natCast_zero]; grind
  | succ n ih => rw [Semiring.pow_succ, ih, Semiring.natCast_succ]; grind

private theorem power_mul_nat (b : R) (M n : Nat) :
    b^(n*M) = (b^M)^n := by
  induction n with
  | zero => rw [Nat.zero_mul, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.succ_mul, Semiring.pow_add, ih, Semiring.pow_succ]

/-- If D-1 is square-zero, the inverse of D^d is 1-d(D-1). -/
theorem negative_power (D : R) (h : (D-1)^2 = 0) (d : Nat) :
    D^d * (1 - (d : R) * (D-1)) = 1 := by
  rw [power_linear D h]
  grind

/-- Equation (5) in the ring of numerators modulo the original denominator
(b^M-1)^2. The quotient is encoded by the single relation h. The numerator
of the periodic square is L^2. c and r represent the two modular inverses.
The copy count t is arbitrary, not necessarily a power of two. -/
theorem cyclic_lift (b L c r : R) (M j d t : Nat)
    (hj : j ≤ M) (hd : d < t)
    (h : (b^M-1)^2 = 0) (hc : b^j*c = 1) (hr : b^(j+d*M)*r = 1) :
    let x := b^(M-j) * L^2
    let y := -c * L^2
    b^(t*M-(j+d*M)) * L^2 = x + ((t-1-d : Nat) : R)*(x+y) ∧
    -r * L^2 = y + (d : R)*(x+y) := by
  dsimp only
  have hm : b^M = b^(M-j)*b^j := by
    rw [← Semiring.pow_add, Nat.sub_add_cancel hj]
  have hmc : b^(M-j) = b^M*c := by
    rw [hm]
    grind
  have he : (t-1-d)*M + (M-j) = t*M-(j+d*M) := by
    have hi : t = (t-1-d) + d + 1 := by omega
    have ht : t*M = (t-1-d)*M + d*M + M := by
      calc
        _ = ((t-1-d)+d+1)*M := congrArg (fun n => n*M) hi
        _ = _ := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hi : b^(j+d*M)*(c*(1-(d : R)*(b^M-1))) = 1 := by
    rw [Semiring.pow_add, power_mul_nat]
    have hd' := negative_power (b^M) h d
    grind
  have hr' : r = c*(1-(d : R)*(b^M-1)) := by grind
  constructor
  · rw [← he, Semiring.pow_add, power_mul_nat, power_linear (b^M) h, hmc]
    grind
  · rw [hr', hmc]
    grind

/-- Convention for the low coordinate. Let Q = (D-1)^2, P = L^2,
H = b^j. Then c is the inverse of H modulo Q, and r is P/Q modulo H.
The conclusion is c P/Q = (P/Q - r)/H modulo 1, with denominators
cleared and an explicit witness for the integer difference. -/
theorem low_coordinate (P Q H c k r l : R)
    (hinv : H*c = 1+Q*k) (hres : P-Q*r = H*l) :
    H*c*P - (P-Q*r) = H*Q*(k*l+c*r) := by
  grind

/-- The carry identity is valid even with a negative carry. This statement
checks reconstruction; Euclidean bounds select the actual quotient q. -/
theorem carry_identity (D U V L a q : R) (h : L^2 = D*U+V) :
    (D^2+a*D+1)*L^2 =
      D^2*(U*D+V+a*U+q) + ((U+a*V)*D+V-q*D^2) := by
  rw [h]
  grind

/-! ## §4.3. The two elementary matrices -/

structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R

def mul (X Y : Mat R) : Mat R :=
  ⟨X.a*Y.a+X.b*Y.c, X.a*Y.b+X.b*Y.d,
   X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩

local infixl:70 " ⊙ " => mul
def I : Mat R := ⟨1,0,0,1⟩
def A (a : R) : Mat R := ⟨a,1,0,1⟩
def B (a : R) : Mat R := ⟨1,0,1,a⟩
def invA (w : R) : Mat R := ⟨w,-w,0,1⟩
def U : Mat R := ⟨0,-1,1,2⟩
def J : Mat R := ⟨1,-3,-1,-1⟩
def upper (u : R) : Mat R := ⟨1,u,0,1⟩
def lower (u : R) : Mat R := ⟨1,0,u,1⟩

theorem inverse_A (a w : R) (hw : a*w = 1) :
    A a ⊙ invA w = I ∧ invA w ⊙ A a = I := by
  simp only [A, invA, mul, I, Mat.mk.injEq]
  grind

def invJ (w : R) : Mat R := ⟨w^2,-3*w^2,-w^2,-w^2⟩

theorem inverse_J (w : R) (hw : (-2)*w = 1) :
    J ⊙ invJ w = I ∧ invJ w ⊙ J = I := by
  simp only [J, invJ, mul, I, Mat.mk.injEq]
  grind

/-- Over odd residue rings w is the inverse of a = ±2. -/
theorem common_unipotent (a w : R) (ha : a^2 = 4) (hw : a*w = 1) :
    (B a ⊙ invA w) ⊙ (B a ⊙ invA w) = U := by
  simp only [B, invA, mul, U, Mat.mk.injEq]
  grind

/-- Writing the conjugacies as intertwining equalities avoids division. -/
theorem shear_identities (w : R) (hw : (-2)*w = 1) :
    (U : Mat R) ⊙ J = J ⊙ upper 4 ∧
    A (-2) ⊙ U ⊙ invA w ⊙ J = J ⊙ lower 2 := by
  simp only [A, U, invA, mul, J, upper, lower, Mat.mk.injEq]
  grind

def mpow (X : Mat R) : Nat → Mat R
  | 0 => I
  | n+1 => mpow X n ⊙ X

theorem shear_powers (u : R) (n : Nat) :
    mpow (upper u) n = upper ((n : R)*u) ∧
    mpow (lower u) n = lower ((n : R)*u) := by
  induction n with
  | zero =>
    simp only [mpow, I, upper, lower, Semiring.natCast_zero, Mat.mk.injEq]
    grind
  | succ n ih =>
    rw [mpow, mpow, ih.1, ih.2, Semiring.natCast_succ]
    simp only [upper, lower, mul, Mat.mk.injEq]
    grind

/-! ## §5.1. Exact Padé residuals

'head' is the product of the three known factors squared. The next factors
are encoded by 1 + z^8 * w. The identities exhibit the entire sixth-order
remainder as a polynomial; no estimate of the analytic tail is assumed. -/

def head (u v z : R) := (1+u*z)^2 * (1-z^2)^2 * (1+v*z^4)^2

theorem pade_minus (u z w : R) (hu : u^2 = 1) :
    let Q := 9-10*u*z+13*z^2
    let P := 9+8*u*z-16*z^2
    let F := head u (-1) z
    Q * (F * (1 + z^8*w)) - P =
      -40*u*z^5 + z^6 * (8 + 16*u*z - 14*z^2 + 56*u*z^3 + 32*z^4
        - 32*u*z^5 - 8*z^6 - 24*u*z^7 - 24*z^8 + 16*u*z^9 + 13*z^10
        + z^2*w*Q*F) := by
  dsimp only [head]
  grind

theorem pade_plus (u z w : R) (hu : u^2 = 1) :
    let Q := 9-2*u*z+17*z^2
    let P := 9+16*u*z+4*z^2
    let F := head u 1 z
    Q * (F * (1 + z^8*w)) - P =
      -16*u*z^5 + z^6 * (-4 + 32*u*z - 10*z^2 - 80*u*z^3 - 20*z^4
        + 64*u*z^5 + 16*z^6 - 48*u*z^7 - 12*z^8 + 32*u*z^9 + 17*z^10
        + z^2*w*Q*F) := by
  dsimp only [head]
  grind

end TMAlgebra
