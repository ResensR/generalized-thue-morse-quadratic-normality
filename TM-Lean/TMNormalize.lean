import TMShear
import TMCompat

/-!
# Odd-modulus normalized product (§4.3)

The actual product is the reduction of TMCompat.matrices. Prefixes are
ordered from left to right. The frame H depends on signs alone. Thus an
earlier change of branch cannot alter the odd-part label of a later slot.
-/

namespace TMNormalize
open Lean.Grind TMAlgebra TMShear
attribute [local instance] Semiring.natCast Ring.intCast
local infixl:70 " ⊙ " => TMAlgebra.mul

abbrev R (k : Nat) := Fin (2*k+1)
abbrev M (k : Nat) := Mat (R k)

variable {k : Nat}

private theorem assoc (X Y Z : M k) : (X ⊙ Y) ⊙ Z = X ⊙ (Y ⊙ Z) := by
  simp only [TMAlgebra.mul, Mat.mk.injEq]
  grind

private theorem left_one (X : M k) : I ⊙ X = X := by
  cases X
  simp only [I, TMAlgebra.mul, Mat.mk.injEq]
  grind

private theorem right_one (X : M k) : X ⊙ I = X := by
  cases X
  simp only [I, TMAlgebra.mul, Mat.mk.injEq]
  grind

private theorem det_one : det (I : M k) = 1 := by
  simp only [I,det]; grind

def reduce (k : Nat) (X : Mat Int) : M k := ⟨X.a, X.b, X.c, X.d⟩

theorem reduce_mul (k : Nat) (X Y : Mat Int) :
    reduce k (X ⊙ Y) = reduce k X ⊙ reduce k Y := by
  simp only [reduce, TMAlgebra.mul, Ring.intCast_add, Ring.intCast_mul]

def a (k : Nat) (s : Bool) : R k := if s then -2 else 2
def inv (k : Nat) (s : Bool) : R k := if s then k else -(k : R k)

theorem signed_unit (k : Nat) (s : Bool) : a k s * inv k s = 1 := by
  have h : ((2*k+1 : Nat) : R k) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_self]
    rfl
  rw [Semiring.natCast_succ, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast] at h
  cases s <;> simp only [a,inv,Bool.false_eq_true,ite_true,ite_false] <;> grind

/-- The true integer product reduced modulo the odd modulus. -/
def G (k : Nat) (w : TMGeometry.Word) := reduce k (TMCompat.matrices w)

/-- The reference product (all A) and its inverse. -/
def H (k : Nat) : List Bool → M k
  | [] => I
  | s :: ss => A (a k s) ⊙ H k ss

def D (k : Nat) : List Bool → M k
  | [] => I
  | s :: ss => D k ss ⊙ invA (inv k s)

def normalized (k : Nat) (w : TMGeometry.Word) :=
  G k w ⊙ D k (w.map Prod.fst)

def label (k : Nat) (ss : List Bool) (s : Bool) :=
  H k ss ⊙ localRatio k s ⊙ D k ss

private theorem G_nil (k : Nat) : G k [] = I := by
  simp only [G, TMCompat.matrices, reduce, I, Ring.intCast_zero, Ring.intCast_one]

private theorem G_cons (k : Nat) (s c : Bool) (w : TMGeometry.Word) :
    G k ((s,c)::w) = (if c then B (a k s) else A (a k s)) ⊙ G k w := by
  rw [G, TMCompat.matrices, reduce_mul, G]
  have htwo : ((2:Int):R k)=2 := Ring.intCast_ofNat 2
  cases c <;> cases s <;>
    simp only [a, TMCompat.factor, TMGeometry.coeff, Bool.false_eq_true, ite_true, ite_false,
      A,B, reduce, Ring.intCast_zero, Ring.intCast_one, Ring.intCast_neg, htwo]

theorem G_append (k : Nat) (w u : TMGeometry.Word) :
    G k (w++u) = G k w ⊙ G k u := by
  induction w with
  | nil => rw [List.nil_append, G_nil, left_one]
  | cons l w ih =>
    obtain ⟨s,c⟩ := l
    rw [List.cons_append, G_cons, G_cons, ih, assoc]

theorem reference_inverse (k : Nat) (ss : List Bool) :
    H k ss ⊙ D k ss = I ∧ D k ss ⊙ H k ss = I := by
  induction ss with
  | nil => rw [H, D, left_one]; exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨hu,hv⟩ := inverse_A _ _ (signed_unit k s)
    constructor
    · rw [H, D, ← assoc, assoc _ (H k ss), ih.1, right_one, hu]
    · rw [D, H, ← assoc, assoc _ (invA _), hv, right_one, ih.2]

theorem H_append (k : Nat) (ss : List Bool) (s : Bool) :
    H k (ss++[s]) = H k ss ⊙ A (a k s) := by
  induction ss with
  | nil => rw [List.nil_append, H, H, H, right_one, left_one]
  | cons p ss ih => rw [List.cons_append,H,H,ih,assoc]

theorem D_append (k : Nat) (ss : List Bool) (s : Bool) :
    D k (ss++[s]) = invA (inv k s) ⊙ D k ss := by
  induction ss with
  | nil => rw [List.nil_append, D, D, D, right_one, left_one]
  | cons p ss ih => rw [List.cons_append,D,D,ih,assoc]

private theorem ratio (k : Nat) (s : Bool) :
    localRatio k s = B (a k s) ⊙ invA (inv k s) := by
  cases s <;> rfl

/-- A step along A leaves the normalized state unchanged. A B-step
multiplies it on the right by a label determined only by the signs. -/
theorem normalized_step (k : Nat) (w : TMGeometry.Word) (s c : Bool) :
    normalized k (w++[(s,c)]) = if c then
      normalized k w ⊙ label k (w.map Prod.fst) s else normalized k w := by
  unfold normalized
  rw [G_append, G_cons, G_nil, right_one, List.map_append, List.map_cons, List.map_nil,
    D_append, assoc, ← assoc _ (invA _)]
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    rw [(inverse_A _ _ (signed_unit k s)).1, left_one]
  · simp only [ite_true, label, ratio]
    rw [← assoc (G k w ⊙ D _ _) _ (D _ _), ← assoc (G k w ⊙ D _ _) (H _ _),
      assoc _ (D _ _) (H _ _), (reference_inverse _ _).2,
      right_one, assoc (G k w) (B _ ⊙ invA _)]

/-- The actual and all-A products have the same determinant. -/
theorem same_det (k : Nat) (w : TMGeometry.Word) :
    det (G k w) = det (H k (w.map Prod.fst)) := by
  induction w with
  | nil => rw [G_nil, List.map_nil, H]
  | cons l w ih =>
    obtain ⟨s,c⟩ := l
    rw [G_cons, List.map_cons, H, det_mul, det_mul, ih]
    cases c
    · rfl
    · simp only [ite_true, det, A, B]
      grind

theorem normalized_det (k : Nat) (w : TMGeometry.Word) :
    det (normalized k w) = 1 := by
  rw [normalized, det_mul, same_det, ← det_mul, (reference_inverse _ _).1, det_one]

theorem label_det (k : Nat) (ss : List Bool) (s : Bool) :
    det (label k ss s) = 1 := by
  have hlocal : det (localRatio k s) = 1 := by
    rw [ratio, det_mul]
    have hi := signed_unit k s
    simp only [B, invA, det]
    grind
  rw [label, det_mul, det_mul, hlocal, Semiring.mul_one, ← det_mul,
    (reference_inverse _ _).1, det_one]

def adj (X : M k) : M k := ⟨X.d,-X.b,-X.c,X.a⟩

private theorem inverse_det_one (X : M k) (h : det X = 1) :
    X ⊙ adj X = I ∧ adj X ⊙ X = I := by
  simp only [TMAlgebra.mul, adj, I, Mat.mk.injEq, det] at *
  grind

/-- Invertibility of the true odd-modulus path product. -/
theorem actual_inverse (k : Nat) (w : TMGeometry.Word) :
    ∃ Y : M k, G k w ⊙ Y = I ∧ Y ⊙ G k w = I := by
  let ss := w.map Prod.fst
  have hre : normalized k w ⊙ H k ss = G k w := by
    rw [normalized, assoc, (reference_inverse k ss).2, right_one]
  obtain ⟨h₁,h₂⟩ := inverse_det_one _ (normalized_det k w)
  refine ⟨D k ss ⊙ adj (normalized k w), ?_⟩
  rw [← hre]
  constructor
  · rw [← assoc, assoc _ (H k ss), (reference_inverse k ss).1, right_one, h₁]
  · rw [← assoc, assoc _ (adj _), h₂, right_one, (reference_inverse k ss).2]

/-- Right multiplication by a B-label has an explicit two-sided inverse
and preserves determinant one. This is the odd permutation property. -/
theorem label_permutation (k : Nat) (ss : List Bool) (s : Bool) (X : M k) :
    let C := label k ss s
    X ⊙ C ⊙ adj C = X ∧ X ⊙ adj C ⊙ C = X ∧ det (X ⊙ C) = det X := by
  dsimp only
  obtain ⟨hi,hj⟩ := inverse_det_one _ (label_det k ss s)
  rw [assoc _ (label _ _ _), hi, right_one, assoc _ (adj _), hj, right_one,
    det_mul, label_det, Semiring.mul_one]
  exact ⟨rfl,rfl,rfl⟩

/-- The second label after a negative sign is conjugated by the SAME
prefix frame as the first, with the extra A and its inverse inside. -/
theorem next_label (k : Nat) (ss : List Bool) (s : Bool) :
    label k (ss++[true]) s = H k ss ⊙ adjacent k s ⊙ D k ss := by
  rw [label, H_append, D_append, adjacent]
  simp only [a, inv, ite_true, assoc]

/-- The two actions used by one window are exactly the two adjacent labels.
The first letter is negative. The second sign is arbitrary. -/
theorem two_choices (k : Nat) (w : TMGeometry.Word) (s : Bool) :
    normalized k (w++[(true,true),(s,false)]) =
      normalized k w ⊙ label k (w.map Prod.fst) true ∧
    normalized k (w++[(true,false),(s,true)]) =
      normalized k w ⊙ label k (w.map Prod.fst ++ [true]) s := by
  constructor
  · rw [← List.singleton_append (x := (true,true)), ← List.append_assoc,
      normalized_step, normalized_step]
    rfl
  · rw [← List.singleton_append (x := (true,false)), ← List.append_assoc,
      normalized_step, normalized_step, List.map_append]
    rfl

/-- Bridge to TMShear.independent_generation for the actual labels of
an arbitrary prefix, with no extra hypotheses on the prefix frame. -/
theorem paired_generation (k e : Nat) (ss : List Bool) (s : Bool)
    (x y : Fin (2^e)) (X : M k) (h : det X = 1) :
    let P := label k ss true
    let Q := label k (ss++[true]) s
    ∃ i j r u t : Nat, i+j+r+u+t ≤ 5*(2*k) ∧
      scalarWord e x y i j r u t = 1 ∧
      X = word (mpow (P ⊙ P) (2^e)) (mpow (Q ⊙ Q) (2^e)) i j r u t := by
  dsimp only
  rw [next_label]
  obtain ⟨hh,hd⟩ := reference_inverse k ss
  exact independent_generation k e s x y (H k ss) (D k ss) hd hh X h

end TMNormalize
