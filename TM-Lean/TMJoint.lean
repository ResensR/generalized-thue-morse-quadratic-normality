import TMNormalize
import TMScalar
import TMShear

/-!
# Simultaneous vertical and odd-part control in §4.3

After choosing repeated identical pairs of labels, each active slot is a
Boolean choice. False denotes the first label (P), true the adjacent label
(Q). Letters act by right multiplication in list order. Unused slots are
identities. The common conjugating matrix is arbitrary and the odd modulus
is 2*k+1, possibly one. No prime-modulus hypothesis is used.
-/

namespace TMJoint

open Lean.Grind TMAlgebra TMShear
attribute [local instance] Semiring.natCast Ring.intCast
local infixl:70 " ⊙ " => TMAlgebra.mul

abbrev OddMat (k : Nat) := Mat (Fin (2*k+1))
abbrev UnitSpace (e : Nat) := Fin (2^e)

variable {k e : Nat}

private theorem assoc (X Y Z : OddMat k) : (X ⊙ Y) ⊙ Z = X ⊙ (Y ⊙ Z) := by
  simp only [TMAlgebra.mul, Mat.mk.injEq]
  grind

private theorem left_one (X : OddMat k) : I ⊙ X = X := by
  cases X
  simp only [I, TMAlgebra.mul, Mat.mk.injEq]
  grind

private theorem right_one (X : OddMat k) : X ⊙ I = X := by
  cases X
  simp only [I, TMAlgebra.mul, Mat.mk.injEq]
  grind

def value (a b : UnitSpace e) : List Bool → UnitSpace e
  | [] => 1
  | c::cs => (if c then b else a) * value a b cs

def matrix (P Q : OddMat k) : List Bool → OddMat k
  | [] => I
  | c::cs => (if c then Q else P) ⊙ matrix P Q cs

def Hit (a b : UnitSpace e) (P Q : OddMat k) (n : Nat) (u : UnitSpace e)
    (X : OddMat k) : Prop :=
  ∃ w : List Bool, w.length = n ∧ value a b w = u ∧ matrix P Q w = X

private theorem value_append (a b : UnitSpace e) (w v : List Bool) :
    value a b (w++v) = value a b w * value a b v := by
  induction w with
  | nil => simp [value,Semiring.one_mul]
  | cons c w ih => rw [List.cons_append,value,value,ih, Semiring.mul_assoc]

private theorem matrix_append (P Q : OddMat k) (w v : List Bool) :
    matrix P Q (w++v) = matrix P Q w ⊙ matrix P Q v := by
  induction w with
  | nil => rw [List.nil_append,matrix,left_one]
  | cons c w ih => rw [List.cons_append,matrix,matrix,ih,assoc]

variable {a b u v : UnitSpace e} {P Q X Y : OddMat k} {n m : Nat}

theorem Hit.seq (hx : Hit a b P Q n u X) (hy : Hit a b P Q m v Y) :
    Hit a b P Q (n+m) (u*v) (X ⊙ Y) := by
  obtain ⟨w,rfl,rfl,rfl⟩ := hx
  obtain ⟨z,rfl,rfl,rfl⟩ := hy
  exact ⟨w++z,List.length_append, value_append ..,matrix_append ..⟩

theorem Hit.power (hx : Hit a b P Q n u X) (i : Nat) :
    Hit a b P Q (n*i) (u^i) (mpow X i) := by
  induction i with
  | zero =>
    rw [Nat.mul_zero, Semiring.pow_zero,mpow]
    exact ⟨[],rfl,rfl,rfl⟩
  | succ i ih =>
    rw [Nat.mul_succ,Semiring.pow_succ,mpow]
    exact ih.seq hx

private theorem hitP : Hit a b P Q 1 a P :=
  ⟨[false],rfl,by simp [value,Semiring.mul_one],by simp [matrix,right_one]⟩
private theorem hitQ : Hit a b P Q 1 b Q :=
  ⟨[true],rfl,by simp [value,Semiring.mul_one],by simp [matrix,right_one]⟩

private theorem blocks (x y : UnitSpace e) (P Q : OddMat k) (i j r s t : Nat) :
    Hit (1+2*x) (1+2*y) P Q ((2*2^e)*(i+j+r+s+t)) (scalarWord e x y i j r s t)
     (word (mpow (P ⊙ P) (2^e)) (mpow (Q ⊙ Q) (2^e)) i j r s t) := by
  have hp : Hit (1+2*x) (1+2*y) P Q 1 (1+2*x) P := hitP
  have hq : Hit (1+2*x) (1+2*y) P Q 1 (1+2*y) Q := hitQ
  have L := (hp.seq hp).power (2^e)
  have R := (hq.seq hq).power (2^e)
  simp only [Nat.mul_add,scalarWord,word]
  exact ((((R.power i).seq (L.power j)).seq (R.power r)).seq (L.power s)).seq (R.power t)

/-- Five bounded power blocks suffice to hit any odd target with scalar 1. -/
theorem neutral (x y : UnitSpace e) (neg : Bool) (H D : OddMat k)
    (hd : D ⊙ H = I) (hh : H ⊙ D = I) (X : OddMat k) (hx : det X = 1) :
    let P := H ⊙ localRatio k true ⊙ D
    let Q := H ⊙ adjacent k neg ⊙ D
    ∃ n ≤ (2*2^e)*(5*(2*k)), Hit (1+2*x) (1+2*y) P Q n 1 X := by
  dsimp only
  obtain ⟨i,j,r,s,t,hbound,hscalar,hmat⟩ :=
    independent_generation k e neg x y H D hd hh X hx
  refine ⟨_,Nat.mul_le_mul_left (2*2^e) hbound,?_⟩
  have out := blocks x y (H ⊙ localRatio k true ⊙ D) (H ⊙ adjacent k neg ⊙ D) i j r s t
  rw [hscalar,← hmat] at out
  exact out

private theorem local_det (k : Nat) : det (localRatio k true) = 1 := by
  have h : ((2*k+1 : Nat) : Fin (2*k+1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_self]
    rfl
  rw [Semiring.natCast_succ, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast] at h
  simp only [localRatio, ite_true, B, invA, TMAlgebra.mul, det]
  grind

private theorem isOne : det (I : OddMat k) = 1 := by
  simp only [I,det]; grind

private theorem mpow_det (H D : OddMat k) (hh : H ⊙ D = I) (i : Nat) :
    det (mpow (H ⊙ localRatio k true ⊙ D) i) = 1 := by
  induction i with
  | zero => exact isOne
  | succ i ih =>
    rw [mpow,det_mul,ih,Semiring.one_mul,det_mul,det_mul,local_det,
        Semiring.mul_one,← det_mul,hh,isOne]

private def inv (V : OddMat k) : OddMat k := ⟨V.d,-V.b,-V.c,V.a⟩

private theorem inv_spec (V : OddMat k) (hv : det V = 1) :
    det (inv V) = 1 ∧ V ⊙ inv V = I := by
  simp only [det,inv,TMAlgebra.mul,I,Mat.mk.injEq] at *
  grind

private theorem budget (k e i : Nat) (hi : i ≤ 2^e) :
    i + (2*2^e)*(5*(2*k)) ≤ 2^e * (2*k+1)^4 := by
  have step : 1+2*(5*(2*k)) ≤ (2*k+1)^4 := by
    cases k with
    | zero => decide
    | succ k => grind
  have h := Nat.mul_le_mul_left (2^e) step
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2^e) 2] at h
  omega

/-- Reach a chosen power of the first scalar and an arbitrary odd target
simultaneously within D₀=2^e (2k+1)^4 active opportunities. -/
theorem simultaneous (x y : UnitSpace e) (neg : Bool) (H D : OddMat k)
    (hd : D ⊙ H = I) (hh : H ⊙ D = I) (X : OddMat k) (hx : det X = 1)
    (i : Nat) (hi : i ≤ 2^e) :
    let P := H ⊙ localRatio k true ⊙ D
    let Q := H ⊙ adjacent k neg ⊙ D
    ∃ n ≤ 2^e * (2*k+1)^4, Hit (1+2*x) (1+2*y) P Q n ((1+2*x)^i) X := by
  let P := H ⊙ localRatio k true ⊙ D
  let Q := H ⊙ adjacent k neg ⊙ D
  have hp : Hit (1+2*x) (1+2*y) P Q 1 (1+2*x) P := hitP
  have hpi := hp.power i
  obtain ⟨hdet,hinv⟩ := inv_spec _ (mpow_det H D hh i)
  obtain ⟨n,hn,hw⟩ := neutral x y neg H D hd hh (inv (mpow P i) ⊙ X)
    (by rw [det_mul,hdet,hx,Semiring.one_mul])
  have hcomp := hpi.seq hw
  change mpow P i ⊙ inv (mpow P i) = I at hinv
  rw [Nat.one_mul, Semiring.mul_one, ← assoc, hinv, left_one] at hcomp
  exact ⟨i+n,Nat.le_trans (Nat.add_le_add_left hn i) (budget k e i hi),hcomp⟩

private theorem cast_dvd (e : Nat) (x y : Int) (h : (x : Fin (2^e)) = (y : Fin (2^e))) :
    (2:Int)^e ∣ x-y := by
  have hx := congrArg Fin.val h
  rw [Lean.Grind.Fin.val_intCast,Lean.Grind.Fin.val_intCast, Int.natCast_pow] at hx
  change (x % (2:Int)^e).toNat = (y % (2:Int)^e).toNat at hx
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have ne : (2:Int)^e ≠ 0 := Int.pow_ne_zero (by decide)
  have hx0 := Int.emod_nonneg x ne
  have hy0 := Int.emod_nonneg y ne
  omega

private theorem scalar_rep (e : Nat) (s : Bool) (w : List Bool) (hw : 1 ≤ w.length) :
    ∃ x : UnitSpace e, (TMScalar.scalar s w : UnitSpace e) = 1+2*x := by
  cases w with
  | nil => simp at hw
  | cons c w =>
    let v := TMScalar.scalar s (c::w)
    have hv : v = 1+2*(v/2) := by
      cases s <;> cases c <;> simp [v,TMScalar.scalar,TMScalar.series,TMScalar.coeff] <;> omega
    refine ⟨((v/2 : Int) : UnitSpace e), ?_⟩
    have hc := congrArg (fun z : Int => (z : UnitSpace e)) hv
    simp only [Ring.intCast_add, Ring.intCast_mul] at hc
    exact hc

/-- The orbit of a single odd vertical coordinate contains at least
2^(e-3) distinct residues. They are exactly the first scalar powers used
in the simultaneous generation theorem below. -/
theorem separated (e : Nat) (w : List Bool) (u : Int) (he : 4 ≤ e)
    (hw : e ≤ w.length) (hg : TMScalar.good w) (hu : u%2=1)
    (i j : Nat) (hij : i < j) (hj : j < 2^(e-3)) :
    (TMScalar.scalar true w : UnitSpace e)^i * (u : UnitSpace e) ≠
      (TMScalar.scalar true w : UnitSpace e)^j * (u : UnitSpace e) := by
  intro eq
  apply TMScalar.scalar_separation w e i j u he hw hg hu hij hj
  apply cast_dvd
  rw [Ring.intCast_mul,Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_pow]
  exact eq.symm

/-- Joint reachability for the actual vertical return scalars and odd
generators of a common window, allowing any common change of basis.
The same word acts on both factors. The remaining slots are idle. -/
theorem window_reach (e : Nat) (he : 4 ≤ e) (s : Bool) (w : List Bool)
    (hw : e ≤ w.length) (hg : TMScalar.good (s::w))
    (H D : OddMat k) (hd : D ⊙ H = I) (hh : H ⊙ D = I) :
    let P := H ⊙ localRatio k true ⊙ D
    let Q := H ⊙ adjacent k s ⊙ D
    let a := (TMScalar.scalar true (s::w) : UnitSpace e)
    let b := (TMScalar.scalar s w : UnitSpace e)
    ∀ u : Int, u%2=1 →
      (∀ i j : Nat, i < j → j < 2^(e-3) →
        a^i*(u : UnitSpace e) ≠ a^j*(u : UnitSpace e)) ∧
      (∀ i : Nat, i < 2^(e-3) → ∀ X : OddMat k, det X = 1 →
        ∃ v : List Bool, v.length ≤ 2^e*(2*k+1)^4 ∧
          value a b v*(u : UnitSpace e) = a^i*(u : UnitSpace e) ∧ matrix P Q v = X) := by
  dsimp only
  intro u hu
  have hws : e ≤ (s::w).length := by simp; omega
  refine ⟨separated e (s::w) u he hws hg hu, ?_⟩
  intro i hi X hX
  obtain ⟨x,hx⟩ := scalar_rep e true (s::w) (by omega)
  obtain ⟨y,hy⟩ := scalar_rep e s w (by omega)
  have hi' := Nat.le_trans (Nat.le_of_lt hi)
    (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.sub_le e 3))
  obtain ⟨n,hn,v,hv,ha,hb⟩ := simultaneous x y s H D hd hh X hX i hi'
  exact ⟨v,hv ▸ hn,by rw [hx,hy,ha],hb⟩

/-! ## Realization by actual signed matrix paths -/

open TMGeometry
abbrev Chunk := Bool × List Bool

/-- A chunk starts with a negative and the next sign s. The remaining
tail can include padding, not just the e signs required to reset. -/
def signs (c : Chunk) : List Bool := true :: c.1 :: c.2

def first (c : Chunk) : UnitSpace e :=
  (TMScalar.scalar true (c.1::c.2) : UnitSpace e)

def second (c : Chunk) : UnitSpace e :=
  (TMScalar.scalar c.1 c.2 : UnitSpace e)

def ready (a b : UnitSpace e) (P Q : OddMat k) : List Bool → List Chunk → Prop
  | _, [] => True
  | ss, c :: cs =>
    e ≤ c.2.length ∧ first c = a ∧ second c = b ∧
    TMNormalize.label k ss true = P ∧ TMNormalize.label k (ss++[true]) c.1 = Q ∧
    ready a b P Q (ss++signs c) cs

def pass (w : List Bool) : Word := w.map (fun s => (s,false))

def chunkPath (c : Chunk) (d : Bool) : Word :=
  [(true,!d),(c.1,d)] ++ pass c.2

def forwards (w : Word) (p : Point) := rows w.reverse p

private theorem join (w v : Word) (p : Point) :
    forwards (w++v) p = forwards v (forwards w p) := by
  simp only [forwards,List.reverse_append,TMCompat.rows_append]

private theorem passSign (w : List Bool) : (pass w).map Prod.fst = w := by
  simp [pass,Function.comp_def]

private theorem forwardsA (w : List Bool) (p : Point) :
    forwards (pass w) p = TMScalar.runA w p := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    change forwards ([(s,false)] ++ pass w) p = _
    rw [join,ih]
    rfl

private theorem passNorm (pre : Word) (w : List Bool) :
    TMNormalize.normalized k (pre++pass w) = TMNormalize.normalized k pre := by
  induction w generalizing pre with
  | nil => simp [pass]
  | cons s w ih =>
    change TMNormalize.normalized k (pre++([(s,false)]++pass w)) = _
    rw [← List.append_assoc,ih,TMNormalize.normalized_step]
    rfl

private theorem axisA {p : Point} {z : Int} (hp : TMScalar.axis e p z) (w : List Bool) :
    TMScalar.axis e (TMScalar.runA w p) z := by
  induction w generalizing p with
  | nil => exact hp
  | cons s w ih =>
    rw [TMScalar.runA]
    apply ih
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hp
    simp only [TMScalar.branchA, TMScalar.axis]
    exact ⟨⟨TMScalar.coeff s*i,by grind⟩,⟨i+j,by grind⟩⟩

private theorem axisB {p : Point} {z : Int} (hp : TMScalar.axis e p z)
    (s : Bool) (w : List Bool) (hw : e ≤ w.length) :
    TMScalar.axis e (TMScalar.window s w p) (TMScalar.scalar s w*z) := by
  obtain ⟨hx,hy⟩ := TMScalar.runA_formula w (TMScalar.branchB s p)
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hp
  have hd : (2:Int)^e ∣ 2^w.length :=
    ⟨2^(w.length-e),by rw [←Int.pow_add,Nat.add_sub_of_le hw]⟩
  refine ⟨Int.dvd_trans hd hx,?_⟩
  rw [TMScalar.window,hy]
  refine ⟨TMScalar.series w*i + TMScalar.scalar s w*j,?_⟩
  simp only [TMScalar.scalar, TMScalar.branchB]
  grind

private theorem chunk_axis {p : Point} {z : Int} (hp : TMScalar.axis e p z)
    (c : Chunk) (hw : e ≤ c.2.length) (d : Bool) :
    ∃ y : Int, TMScalar.axis e (forwards (chunkPath c d) p) y ∧
      (y : UnitSpace e) = (if d then second c else first c)*(z : UnitSpace e) := by
  rw [chunkPath, join, forwardsA]
  cases d with
  | false =>
    exact ⟨_,axisB hp true (c.1::c.2) (by simp; omega), Ring.intCast_mul _ _⟩
  | true =>
    exact ⟨_,axisB (axisA hp [true]) c.1 c.2 hw,Ring.intCast_mul _ _⟩

private theorem chunk_norm (pre : Word) (c : Chunk) (d : Bool)
    (hP : TMNormalize.label k (pre.map Prod.fst) true = P)
    (hQ : TMNormalize.label k (pre.map Prod.fst++[true]) c.1 = Q) :
    TMNormalize.normalized k (pre++chunkPath c d) =
      TMNormalize.normalized k pre ⊙ (if d then Q else P) := by
  rw [chunkPath, ← List.append_assoc, passNorm]
  cases d with
  | false => rw [← hP]; exact (TMNormalize.two_choices k pre c.1).1
  | true => rw [← hQ]; exact (TMNormalize.two_choices k pre c.1).2

/-- With common labels, any abstract word of admissible length can be
played in the given sign schedule. Unused slots are filled with A's.
Both outputs refer to the SAME branch string. -/
theorem realize (pre : Word) (cs : List Chunk) (v : List Bool)
    (hr : ready a b P Q (pre.map Prod.fst) cs)
    (hlen : v.length ≤ cs.length) (p : Point) (z : Int) (hp : TMScalar.axis e p z) :
    ∃ w : Word, w.map Prod.fst = cs.flatMap signs ∧
      TMNormalize.normalized k (pre++w) = TMNormalize.normalized k pre ⊙ matrix P Q v ∧
      ∃ y : Int, TMScalar.axis e (forwards w p) y ∧ (y : UnitSpace e) = value a b v * (z : UnitSpace e) := by
  induction v generalizing pre cs p z with
  | nil =>
    refine ⟨pass (cs.flatMap signs),passSign _,?_,z,?_,?_⟩
    · rw [passNorm,matrix,right_one]
    · rw [forwardsA]; exact axisA hp _
    · rw [value,Semiring.one_mul]
  | cons d v ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [ready] at hr
      obtain ⟨hc,hf,hs,hP,hQ,ht⟩ := hr
      have hz : (chunkPath c d).map Prod.fst = signs c := by
        rw [chunkPath,List.map_append,passSign]
        rfl
      have hnext : ready a b P Q ((pre++chunkPath c d).map Prod.fst) cs := by
        rw [List.map_append,hz]; exact ht
      obtain ⟨y,hy,hy'⟩ := chunk_axis hp c hc d
      obtain ⟨w,h₁,h₂,t,h₃,h₄⟩ := ih _ _ hnext (by simpa using hlen) _ _ hy
      refine ⟨chunkPath c d ++ w,?_,?_,t,?_,?_⟩
      · rw [List.map_append,hz,h₁,List.flatMap_cons]
      · rw [←List.append_assoc,h₂,chunk_norm pre c d hP hQ,assoc,matrix]
      · rw [join]; exact h₃
      · rw [h₄,hy',hs,hf,value]
        grind

/-- The repeated labels are those of a chosen good reference window
following ss. Every one of the 2^(e-3) vertical targets, together with
any desired SL₂ right multiplier, is achieved on the SAME fixed schedule
by actual A/B branches. Distinctness of these targets is 'separated'. -/
theorem full_reach (e k : Nat) (he : 4 ≤ e) (ss : List Bool)
    (r : Chunk) (hr : e ≤ r.2.length) (hg : TMScalar.good (r.1::r.2))
    (pre : Word) (cs : List Chunk)
    (hc : ready (first (e:=e) r) (second r)
      (TMNormalize.label k ss true) (TMNormalize.label k (ss++[true]) r.1)
      (pre.map Prod.fst) cs)
    (hlen : 2^e*(2*k+1)^4 ≤ cs.length)
    (p : Point) (u : Int) (ha : TMScalar.axis e p u) (hu : u%2=1)
    (i : Nat) (hi : i < 2^(e-3)) (X : OddMat k) (hx : det X = 1) :
    ∃ w : Word, w.map Prod.fst = cs.flatMap signs ∧
      TMNormalize.normalized k (pre++w) = TMNormalize.normalized k pre ⊙ X ∧
      ∃ y : Int, TMScalar.axis e (forwards w p) y ∧
           (y : UnitSpace e) = first r ^ i * (u : UnitSpace e) := by
  obtain ⟨hh,hd⟩ := TMNormalize.reference_inverse k ss
  obtain ⟨v,hv,hs,hm⟩ := (window_reach e he r.1 r.2 hr hg _ _ hd hh u hu).2 i hi X hx
  rw [← TMNormalize.next_label] at hm
  obtain ⟨w,h₁,h₂,t,h₃,h₄⟩ := realize pre cs v hc (by omega) p u ha
  refine ⟨w,h₁,?_,t,h₃,h₄.trans hs⟩
  rw [h₂]
  rw [← hm]
  rfl

end TMJoint
