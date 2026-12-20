import TMAlgebra
import Std

/-!
# Finite-ring pivots and generation of SL₂ by the local choices in §4.3

The pivot argument uses eventual repetition of powers, avoiding prime
factorization and the Chinese remainder theorem. It works in every finite
commutative ring. The last results specialize to actual finite residue rings.
-/

namespace TMShear

open Lean.Grind TMAlgebra
attribute [local instance] Semiring.natCast
local infixl:70 " ⊙ " => TMAlgebra.mul

variable {R : Type} [CommRing R]

/-- In a finite range, some term occurs again after at least doubling its index.
Instead of counting cardinalities, delete a possible value and recurse. -/
private theorem far_repeat {α : Type} (f : Nat → α) (xs : List α)
    (N : Nat) (cover : ∀ n ≥ N, f n ∈ xs) :
    ∃ m ≥ N, ∃ k : Nat, f m = f (m+m+k) := by
  induction xs generalizing N with
  | nil => simpa using cover N (Nat.le_refl N)
  | cons x xs ih =>
    by_cases occurs : ∃ i ≥ N, f i = x
    · obtain ⟨i, hi, hxi⟩ := occurs
      by_cases later : ∃ j ≥ i+i, f j = x
      · obtain ⟨j, hj, hxj⟩ := later
        obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le hj
        exact ⟨i, hi, k, by rw [← eq, hxi, hxj]⟩
      · have tail : ∀ j ≥ i+i, f j ∈ xs := by
          intro j hj
          exact (List.mem_cons.mp (cover j (by omega))).resolve_left
            (fun h => later ⟨j, hj, h⟩)
        obtain ⟨m, hm, k, heq⟩ := ih (i+i) tail
        exact ⟨m, by omega, k, heq⟩
    · apply ih N
      intro j hj
      exact (List.mem_cons.mp (cover j hj)).resolve_left
        (fun h => occurs ⟨j, hj, h⟩)

private theorem pow_product (a d : R) (m : Nat) :
    (a*d)^m = a^m * d^m := by
  induction m with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ m ih => simp only [Semiring.pow_succ, ih]; grind

/-- Over a finite commutative ring, any unimodular row (a,b) has a unit
pivot of the form a + tb. Here d and -c witness unimodularity. -/
theorem unit_pivot (xs : List R) (cover : ∀ x : R, x ∈ xs)
    (a b c d : R) (h : a*d-b*c=1) :
    ∃ t u : R, (a+t*b)*u=1 := by
  obtain ⟨m, hm, k, repeatEq⟩ := far_repeat (fun n => a^n) xs 1 (fun _ _ => cover _)
  change a^m = a^(m+m+k) at repeatEq
  rw [Nat.add_assoc, Semiring.pow_add] at repeatEq
  let e := a^(m+k)
  let f := 1-e
  have hzero : f*a^m=0 := by
    dsimp [f, e]
    grind
  have horth : f*e=0 := by
    change f*a^(m+k)=0
    rw [Semiring.pow_add]
    grind
  let r := a^(m+k-1)
  have he : e=a*r := by
    change a^(m+k)=a*a^(m+k-1)
    calc
      _ = a^(m+k-1+1) := congrArg (fun i : Nat => a^i) (by omega)
      _ = _ := by rw [Semiring.pow_succ]; grind
  let s := -f*c*copies (a*d) m
  have hf : f=b*s := by
    have hg := geometric (a*d) m
    rw [pow_product] at hg
    dsimp [s]
    grind
  refine ⟨(1-a)*s, e*r+f, ?_⟩
  have one : e+f=1 := by dsimp [f]; grind
  grind

/-- Determinant of a matrix in the concrete encoding of TMAlgebra. -/
def det (X : Mat R) : R := X.a * X.d - X.b * X.c

theorem det_mul (X Y : Mat R) : det (X ⊙ Y) = det X * det Y := by
  simp only [det, TMAlgebra.mul]
  grind

private theorem assoc (X Y Z : Mat R) : (X ⊙ Y) ⊙ Z = X ⊙ (Y ⊙ Z) := by
  simp only [TMAlgebra.mul, Mat.mk.injEq]
  grind

private theorem left_one (X : Mat R) : I ⊙ X = X := by
  cases X
  simp only [I, TMAlgebra.mul, Mat.mk.injEq]
  grind

private theorem right_one (X : Mat R) : X ⊙ I = X := by
  cases X
  simp only [I, TMAlgebra.mul, Mat.mk.injEq]
  grind

/-- A unit pivot gives a factorization with five alternating shears.
The parameter of the second factor is always one. -/
theorem five_shears (xs : List R) (cover : ∀ x : R, x ∈ xs)
    (X : Mat R) (h : det X = 1) :
    ∃ y z v t : R, X = lower y ⊙ upper 1 ⊙ lower z ⊙ upper v ⊙ lower t := by
  obtain ⟨a,b,c,d⟩ := X
  change a*d-b*c=1 at h
  obtain ⟨t,u,hu⟩ := unit_pivot xs cover a b c d h
  let p := a+t*b
  let v := (b-1)*u
  let y := c+t*d+(1-p)*(d-v*(c+t*d))
  refine ⟨y, p-1, v, -t, ?_⟩
  simp only [p,v,y,lower,upper,TMAlgebra.mul, Mat.mk.injEq]
  grind

/-- Five powers, in alternating order, of matrices X and Y. -/
def word (X Y : Mat R) (i j k l m : Nat) : Mat R :=
  mpow Y i ⊙ mpow X j ⊙ mpow Y k ⊙ mpow X l ⊙ mpow Y m

/-- In a residue ring, all scalars have natural representatives. For units
u and v a power of upper u or lower v can realize any desired parameter. -/
theorem five_powers (xs : List R) (cover : ∀ x : R, x ∈ xs)
    (repr : ∀ x : R, ∃ n : Nat, (n : R) = x)
    (u v r s : R) (hr : u*r=1) (hs : v*s=1)
    (X : Mat R) (h : det X = 1) :
    ∃ i j k l m : Nat, X = word (upper u) (lower v) i j k l m := by
  obtain ⟨a,b,c,d,hX⟩ := five_shears xs cover X h
  obtain ⟨i,hi⟩ := repr (a*s)
  obtain ⟨j,hj⟩ := repr r
  obtain ⟨k,hk⟩ := repr (b*s)
  obtain ⟨l,hl⟩ := repr (c*r)
  obtain ⟨m,hm⟩ := repr (d*s)
  refine ⟨i,j,k,l,m,?_⟩
  rw [word, (shear_powers v i).2, (shear_powers u j).1, (shear_powers v k).2,
    (shear_powers u l).1, (shear_powers v m).2, hi, hj, hk, hl, hm]
  have ai : a*s*v=a := by grind
  have bj : r*u=1 := by grind
  have ck : b*s*v=b := by grind
  have dl : c*r*u=c := by grind
  have em : d*s*v=d := by grind
  rw [ai, bj, ck, dl, em]
  exact hX

private theorem commute_product {A₁ A₂ B₁ B₂ C : Mat R}
    (h₁ : A₁ ⊙ C = C ⊙ B₁) (h₂ : A₂ ⊙ C = C ⊙ B₂) :
    (A₁ ⊙ A₂) ⊙ C = C ⊙ (B₁ ⊙ B₂) := by
  rw [assoc, h₂, ← assoc, h₁, assoc]

private theorem commute_power {P Q C : Mat R} (h : P ⊙ C = C ⊙ Q) (n : Nat) :
    mpow P n ⊙ C = C ⊙ mpow Q n := by
  induction n with
  | zero => rw [mpow, mpow, left_one, right_one]
  | succ n ih =>
    rw [mpow, mpow]
    exact commute_product ih h

/-- Generation by alternating powers is invariant under a common change of
basis. M and N are the original generators, P and Q the transformed ones. -/
theorem change_basis (M N P Q C D : Mat R)
    (hc : C ⊙ D = I) (hd : D ⊙ C = I) (hp : M ⊙ C = C ⊙ P)
    (hq : N ⊙ C = C ⊙ Q)
    (gen : ∀ X : Mat R, det X = 1 → ∃ i j k l m : Nat, X = word P Q i j k l m)
    (X : Mat R) (h : det X = 1) :
    ∃ i j k l m : Nat, X = word M N i j k l m := by
  have h1 : det (I : Mat R) = 1 := by simp only [det,I]; grind
  have hY : det (D ⊙ X ⊙ C) = 1 := by
    rw [det_mul, det_mul, h, Semiring.mul_one, ← det_mul, hd, h1]
  obtain ⟨i,j,k,l,m,hw⟩ := gen _ hY
  have he : word M N i j k l m ⊙ C = C ⊙ word P Q i j k l m :=
    commute_product (commute_product (commute_product (commute_product
      (commute_power hq i) (commute_power hp j)) (commute_power hq k))
      (commute_power hp l)) (commute_power hq m)
  rw [← hw, ← assoc, ← assoc, hc, left_one] at he
  refine ⟨i,j,k,l,m,?_⟩
  have he' := congrArg (fun Z => Z ⊙ D) he
  rw [assoc, assoc, hc, right_one, right_one] at he'
  exact he'.symm

private theorem inverse_pow {x y : R} (h : x*y=1) (n : Nat) :
    x^n*y^n=1 := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih => simp only [Semiring.pow_succ]; grind

/-- The two unipotents of §4.3, each raised to 2^e, still generate SL₂
in at most five alternating powers. Here w is the inverse of -2. -/
theorem unipotent_generation (xs : List R) (cover : ∀ x : R, x ∈ xs)
    (repr : ∀ x : R, ∃ n : Nat, (n : R) = x) (w : R) (hw : -2*w=1)
    (e : Nat) (X : Mat R) (h : det X = 1) :
    ∃ i j k l m : Nat, X = word (mpow U (2^e))
      (mpow (A (-2) ⊙ U ⊙ invA w) (2^e)) i j k l m := by
  obtain ⟨hi,hi'⟩ := inverse_J w hw
  obtain ⟨hp,hq⟩ := shear_identities w hw
  have hp' := commute_power hp (2^e)
  have hq' := commute_power hq (2^e)
  rw [(shear_powers _ _).1] at hp'
  rw [(shear_powers _ _).2] at hq'
  apply change_basis _ _ _ _ _ _ hi hi' hp' hq' _ X h
  have hinv : ((2^e : Nat) : R) * (-w)^e=1 := by
    rw [Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast]
    apply inverse_pow
    grind
  exact five_powers xs cover repr _ _ ((-w)^e*w^2) ((-w)^e*(-w))
    (by grind) (by grind)

/-! ## Specialization to every odd residue ring, including modulus one -/

private theorem repr_fin (q : Nat) [NeZero q] (x : Fin q) :
    (x.val : Fin q) = x := by
  apply Fin.ext
  rw [Fin.val_natCast]
  exact Nat.mod_eq_of_lt x.isLt

private theorem odd_inverse (k : Nat) : (-2 : Fin (2*k+1))*k=1 := by
  have h : ((2*k+1 : Nat) : Fin (2*k+1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_self]
    rfl
  rw [Semiring.natCast_succ, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast] at h
  grind

/-- For modulus 2k+1, k is the inverse of -2 and -k the inverse of 2. -/
def localRatio (k : Nat) (negative : Bool) : Mat (Fin (2*k+1)) :=
  if negative then B (-2) ⊙ invA k else B 2 ⊙ invA (-(k : Fin (2*k+1)))

theorem local_square (k : Nat) (negative : Bool) :
    localRatio k negative ⊙ localRatio k negative = U := by
  have hk := odd_inverse k
  cases negative <;> simp only [localRatio, Bool.false_eq_true, ite_false, ite_true]
  · apply common_unipotent <;> grind
  · apply common_unipotent <;> grind

/-- After removing the common H conjugation, the adjacent local choices are
D_- and A_- D_next A_-^{-1}, with D_a=B_a A_a^{-1}. Their squares are
raised to 2^e so that the accompanying 2-primary units disappear. -/
def adjacent (k : Nat) (negative : Bool) : Mat (Fin (2*k+1)) :=
  A (-2) ⊙ localRatio k negative ⊙ invA k

theorem adjacent_square (k : Nat) (negative : Bool) :
    adjacent k negative ⊙ adjacent k negative = A (-2) ⊙ U ⊙ invA (k : Fin (2*k+1)) := by
  have hi := (inverse_A (-2) _ (odd_inverse k)).2
  rw [adjacent, ← assoc, ← assoc, assoc (A (-2) ⊙ localRatio k negative) (invA k)
      (A (-2)), hi, right_one, assoc (A (-2)), local_square]

/-- On the concrete residue ring modulo 2k+1, every determinant-one matrix
is a positive word (allowing empty powers) in these two powered squares.
The number of alternating power blocks is at most five, for every e. -/
theorem odd_generation (k e : Nat) (negative : Bool)
    (X : Mat (Fin (2*k+1))) (h : det X = 1) :
    let P := localRatio k true
    let Q := adjacent k negative
    ∃ i j r s t : Nat, X = word (mpow (P ⊙ P) (2^e)) (mpow (Q ⊙ Q) (2^e))
      i j r s t := by
  dsimp only
  rw [local_square, adjacent_square]
  let xs := (List.range (2*k+1)).map (fun i : Nat => (i : Fin (2*k+1)))
  have cover : ∀ x : Fin (2*k+1), x ∈ xs := by
    intro x
    exact List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.isLt, repr_fin _ x⟩
  exact unipotent_generation xs cover (fun x => ⟨x.val, repr_fin _ x⟩)
    k (odd_inverse k) e X h

private theorem mpow_reduce {q : Nat} [NeZero q] {u : Fin q} (M C D : Mat (Fin q))
    (hc : C ⊙ D = I) (n : Nat)
    (h : M ⊙ C = C ⊙ upper u ∨ M ⊙ C = C ⊙ lower u) :
    mpow M (n % q) = mpow M n := by
  have he : ((n % q : Nat) : Fin q) = (n : Fin q) := by
    apply Fin.ext
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_mod]
  have hmc : mpow M (n % q) ⊙ C = mpow M n ⊙ C := by
    rcases h with h | h
    · rw [commute_power h, commute_power h, (shear_powers _ _).1,
        (shear_powers _ _).1, he]
    · rw [commute_power h, commute_power h, (shear_powers _ _).2,
        (shear_powers _ _).2, he]
  have hmd := congrArg (fun Z => Z ⊙ D) hmc
  rw [assoc, assoc, hc, right_one, right_one] at hmd
  exact hmd

/-- Each of the five exponents may be reduced modulo q=2k+1. Thus
5(q-1)·2^(e+1) occurrences of the two unsquared local choices suffice. -/
theorem odd_generation_bounded (k e : Nat) (negative : Bool)
    (X : Mat (Fin (2*k+1))) (h : det X = 1) :
    let P := localRatio k true
    let Q := adjacent k negative
    ∃ i j r s t : Nat, i+j+r+s+t ≤ 5*(2*k) ∧
      X = word (mpow (P ⊙ P) (2^e)) (mpow (Q ⊙ Q) (2^e)) i j r s t := by
  dsimp only
  obtain ⟨i,j,r,s,t,hX⟩ := odd_generation k e negative X h
  let q := 2*k+1
  refine ⟨i%q, j%q, r%q, s%q, t%q, ?_, ?_⟩
  · have hq : 0 < q := by unfold q; omega
    have hi := Nat.mod_lt i hq
    have hj := Nat.mod_lt j hq
    have hr := Nat.mod_lt r hq
    have hs := Nat.mod_lt s hq
    have ht := Nat.mod_lt t hq
    unfold q at *
    omega
  · have hinv := (inverse_J _ (odd_inverse k)).1
    obtain ⟨hp,hq⟩ := shear_identities _ (odd_inverse k)
    have hp' := commute_power hp (2^e)
    have hq' := commute_power hq (2^e)
    rw [(shear_powers _ _).1] at hp'
    rw [(shear_powers _ _).2] at hq'
    have P := fun n => mpow_reduce _ _ _ hinv n (.inl hp')
    have Q := fun n => mpow_reduce _ _ _ hinv n (.inr hq')
    rw [hX, local_square, adjacent_square, word, word, Q i, P j, Q r, P s, Q t]

/-! ## Simultaneous control under arbitrary common conjugation -/

private theorem lift_square (x : R) (e : Nat) :
    ∃ z : R, (1+2*x)^(2^e : Nat) = 1+(2:R)^e*2*z := by
  induction e with
  | zero =>
    refine ⟨x, ?_⟩
    rw [Nat.pow_zero, Semiring.pow_one, Semiring.pow_zero]
    grind
  | succ e ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+2^e*z^2, ?_⟩
    rw [Nat.pow_succ, Nat.mul_two, Semiring.pow_add, hz, Semiring.pow_succ]
    grind

/-- An odd scalar attached to a local choice becomes one after taking
its square to the 2^e-th power, also for e=0. -/
theorem scalar_identity (e : Nat) (x : Fin (2^e)) :
    ((1+2*x)*(1+2*x))^(2^e : Nat) = 1 := by
  have hz : (2:Fin (2^e))^e=0 := by
    have hc : ((2^e : Nat) : Fin (2^e))=0 := by
      apply Fin.ext
      rw [Fin.val_natCast, Nat.mod_self]
      rfl
    rw [Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast] at hc
    exact hc
  have hs : (1+2*x)*(1+2*x)=1+2*(2*x+2*x^2) := by grind
  obtain ⟨z,h⟩ := lift_square (2*x+2*x^2) e
  rw [hs, h, hz]
  grind

/-- A scalar word follows the same sequence of powered squares as 'word'.
The local odd scalars are represented as 1+2*x and 1+2*y. -/
def scalarWord (e : Nat) (x y : Fin (2^e)) (i j r s t : Nat) : Fin (2^e) :=
  let P := ((1+2*x)*(1+2*x))^(2^e : Nat)
  let Q := ((1+2*y)*(1+2*y))^(2^e : Nat)
  Q^i * P^j * Q^r * P^s * Q^t

/-- Main conclusion. Any odd-part target in SL₂ is realized by a word in
the two actual local choices after any common conjugation. The very same
word acts trivially on the 2-primary scalar factor. This establishes the
algebraic action, independently of the argument supplying repeated slots. -/
theorem independent_generation (k e : Nat) (negative : Bool)
    (x y : Fin (2^e)) (H D : Mat (Fin (2*k+1))) (hd : D ⊙ H = I) (hh : H ⊙ D = I)
    (X : Mat (Fin (2*k+1))) (h : det X = 1) :
    let P := H ⊙ localRatio k true ⊙ D
    let Q := H ⊙ adjacent k negative ⊙ D
    ∃ i j r s t : Nat, i+j+r+s+t ≤ 5*(2*k) ∧
      scalarWord e x y i j r s t = 1 ∧
      X = word (mpow (P ⊙ P) (2^e)) (mpow (Q ⊙ Q) (2^e)) i j r s t := by
  have hY : det (D ⊙ X ⊙ H) = 1 := by
    rw [det_mul, det_mul, h, Semiring.mul_one, ← det_mul, hd]
    simp only [det, I]
    grind
  obtain ⟨i,j,r,s,t,hb,hw⟩ := odd_generation_bounded k e negative _ hY
  refine ⟨i,j,r,s,t,hb,?_,?_⟩
  · simp only [scalarWord,scalar_identity, Semiring.one_pow, Semiring.one_mul]
  · let P := localRatio k true
    let Q := adjacent k negative
    have hp : (H ⊙ P ⊙ D) ⊙ H = H ⊙ P := by rw [assoc, hd, right_one]
    have hq : (H ⊙ Q ⊙ D) ⊙ H = H ⊙ Q := by rw [assoc, hd, right_one]
    have hp' := commute_power (commute_product hp hp) (2^e)
    have hq' := commute_power (commute_product hq hq) (2^e)
    have he := commute_product (commute_product (commute_product (commute_product
        (commute_power hq' i) (commute_power hp' j)) (commute_power hq' r))
        (commute_power hp' s)) (commute_power hq' t)
    unfold word at hw
    dsimp only [P,Q] at he
    rw [← hw, ← assoc H (D ⊙ X), ← assoc H D, hh, left_one] at he
    have he' := congrArg (fun Z => Z ⊙ D) he
    rw [assoc _ H D, assoc X H D, hh, right_one, right_one] at he'
    exact he'.symm

end TMShear
