import TMDiffusion
import TMOddFiber

/-!
# Projection of the joint diffusion estimate to actual row residues (§4.3)
-/

noncomputable section
namespace TMProject
open TMGeometry

/-- Coordinatewise congruence of integer rows. -/
def congr (M : Nat) (p t : Point) : Prop :=
  (M:Int) ∣ p.1-t.1 ∧ (M:Int) ∣ p.2-t.2

variable {m e k n B l : Nat}
open TMDouble TMReach TMNormalize TMSelector TMDiffusion

theorem congr_of_dvd {M N : Nat} {p t : Point} (h : congr M p t)
    (hd : N ∣ M) : congr N p t :=
  ⟨Int.dvd_trans (Int.ofNat_dvd.mpr hd) h.1, Int.dvd_trans (Int.ofNat_dvd.mpr hd) h.2⟩

/-- Read each path in chronological order, pairing the i-th choice
with the i-th sign on the given schedule. -/
def letters (s : Nat → Bool) (w : List Bool) :=
  ((List.range w.length).map s).zip w

theorem letters_map (s : Nat → Bool) (w : List Bool) :
    (letters s w).map Prod.fst = (List.range w.length).map s :=
  List.map_fst_zip (by simp)

theorem letters_snoc (s : Nat → Bool) (w : List Bool) (b : Bool) :
    letters s (w ++ [b]) = letters s w ++ [(s w.length,b)] := by
  unfold letters
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.zip_append (by simp)]
  rfl

def input (m k : Nat) (p : Point) (hp : mixed p) : Row m × Target k :=
  (⟨(p.1,p.2), (TMRows.parity_iff m p).mpr hp⟩,
    ⟨normalized k [], normalized_det k []⟩)

variable [NeZero m]

/-- Both coordinates of the mixed finite-state walk are determined by
the same literal bit word. The frame cancellation is encoded by normalized. -/
theorem walk_identity (m k : Nat) [NeZero m] (s : Nat → Bool) (p : Point) (hp : mixed p)
    (w : List Bool) :
    let z := TMLaw.walk (advance s (TMActual.perm s k)) (input m k p hp) w
    let r := rows (letters s w).reverse p
    z.1.val = ((r.1 : ZMod (2*m)),(r.2 : ZMod (2*m))) ∧
      z.2.val = normalized k (letters s w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton w b ih =>
    dsimp only at ih ⊢
    rw [TMLaw.walk_snoc, letters_snoc, List.reverse_append, List.reverse_singleton,
        List.singleton_append, rows]
    constructor
    · exact TMActual.update_cast _ _ ih.1 _ _
    · simp only [advance, TMActual.perm_val, ih.2, normalized_step, letters_map]

omit [NeZero m] in
/-- The right side of a row congruence modulo 2m fixes at most one row
state, even if the requested target does not have mixed parity. -/
theorem even_fiber (r₀ : Row m) (t : Point) :
    ∃ r : Row m, ∀ (x : Row m) (u : Point),
      x.val = ((u.1 : ZMod (2*m)),(u.2 : ZMod (2*m))) → congr (2*m) u t → x = r := by
  by_cases h : mixed t
  · refine ⟨⟨(t.1,t.2),(TMRows.parity_iff m t).mpr h⟩,?_⟩
    intro x u hx hu
    apply Subtype.ext
    rw [hx]
    exact Prod.ext ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hu.1).symm
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hu.2).symm
  · refine ⟨r₀,?_⟩
    intro x u hx hu
    have eq : x.val = ((t.1 : ZMod (2*m)),(t.2 : ZMod (2*m))) := by
      rw [hx]
      exact Prod.ext ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hu.1).symm
        ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hu.2).symm
    have hm := x.property
    rw [eq] at hm
    exact False.elim (h ((TMRows.parity_iff m t).mp hm))

section OddPart

attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast
local infixl:70 " ⊙ " => TMAlgebra.mul

/-- The prescribed output in the moving all-A frame, determined before
any branch is read. -/
def target (k : Nat) (ss : List Bool) (t : Point) : R k × R k :=
  let d := D k ss
  ((t.1 : R k)*d.a+(t.2 : R k)*d.c, (t.1 : R k)*d.b+(t.2 : R k)*d.d)

private theorem cast_odd {x y : Int} (hd : (↑(2*k+1) : Int) ∣ x-y) :
    (x : R k) = (y : R k) := by
  apply Fin.ext
  rw [Lean.Grind.Fin.val_intCast, Lean.Grind.Fin.val_intCast]
  exact congrArg Int.toNat (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp hd))

theorem odd_fiber (p t : Point) (w : TMGeometry.Word) (X : Target k)
    (hx : X.val = normalized k w)
    (ht : congr (2*k+1) (rows w.reverse p) t) :
    TMOddFiber.act p X = target k (w.map Prod.fst) t := by
  have h₁ := cast_odd (k := k) ht.1
  have h₂ := cast_odd (k := k) ht.2
  simp only [TMOddFiber.act,target,hx,normalized,G,reduce,TMAlgebra.mul,
    ← h₁,← h₂,TMCompat.row_correct,TMCompat.actRow,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_add,Prod.mk.injEq]
  grind
end OddPart

section Counting

variable {ι : Type*} [Fintype ι]

private theorem total_sum (n : Nat) (f : ι → List Bool → Nat) :
    (∑ i, TMSelector.total n (f i)) = TMSelector.total n (fun w => ∑ i, f i w) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [TMSelector.total, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (ih (fun i w => f i (w ++ [false])))
      (ih (fun i w => f i (w ++ [true])))

/-- A finite fiber of output atoms gives the corresponding path cap. -/
theorem count_cover (n N L : Nat) (E : List Bool → Prop) (F : ι → List Bool → Prop)
    (cover : ∀ w, w.length = n → E w → ∃ i, F i w)
    (caps : ∀ i, N * count n (F i) ≤ L) :
    N * count n E ≤ Fintype.card ι * L := by
  have bound : count n E ≤ ∑ i, count n (F i) := by
    unfold count
    rw [total_sum n (fun i w => indicator (F i w))]
    apply total_mono
    intro w hw
    by_cases he : E w
    · obtain ⟨i, hi⟩ := cover w hw he
      rw [indicator_of_true he, ← indicator_of_true hi]
      exact Finset.single_le_sum (f := fun j => indicator (F j w))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    · rw [indicator_of_false he]
      exact Nat.zero_le _
  apply Nat.le_trans (Nat.mul_le_mul_left N bound)
  rw [Finset.mul_sum]
  simpa only [Finset.card_univ, Nat.nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => N * count n (F i)) L
      (fun i _ => caps i)

end Counting

/-- The row residue event imposes one even row and a single odd-matrix
fiber simultaneously. -/
theorem fiber_count (s : Nat → Bool) (hm : 2*m=2^e) (he : 4 ≤ e)
    (many : rounds (states m k)*requirement e k ≤ TMWindows.negatives s n)
    (p t : Point) (hp : mixed p) :
    states m k * count n (fun w =>
      congr (2^e*(2*k+1)) (rows ((((List.range n).map s).zip w).reverse) p) t) ≤
    Fintype.card {X : Target k // TMOddFiber.act p X = target k ((List.range n).map s) t}
      * (8*2^n) := by
  let x := input m k p hp
  let step := advance (m:=m) s (TMActual.perm s k)
  obtain ⟨r,hr⟩ := even_fiber x.1 t
  refine count_cover n (states m k) (8*2^n) _
    (fun X => fun w => TMLaw.walk step x w = (r,X.val)) ?_
    (fun X => joint_atom s hm he many x (r,X.val))
  intro w hw ht
  have h : congr (2^e*(2*k+1)) (rows (letters s w).reverse p) t := by
    simpa only [letters, hw] using ht
  have hd := congr_of_dvd h (show 2*m ∣ 2^e*(2*k+1) by rw [hm]; exact Nat.dvd_mul_right _ _)
  have ho := congr_of_dvd h (Nat.dvd_mul_left _ _)
  obtain ⟨hy,hz⟩ := walk_identity m k s p hp w
  have hodd := odd_fiber p t (letters s w) _ hz ho
  rw [letters_map, hw] at hodd
  exact ⟨⟨(TMLaw.walk step x w).2,hodd⟩,Prod.ext (hr _ _ hy hd) rfl⟩

private theorem combine {m e q H F A W K : Nat}
    (hm : 2*m = 2^e) (pos : 0 < H)
    (h₁ : (2*m*m*H)*A ≤ F*(8*W))
    (h₂ : q^2*F ≤ K*H) :
    (2^e*q)^2*A ≤ 16*K*W := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    H * ((2^e*q)^2*A) = 2*q^2*((2*m*m*H)*A) := by
      rw [← hm, Nat.mul_pow, Nat.pow_two (2*m)]
      ac_rfl
    _ ≤ 2*q^2*(F*(8*W)) := Nat.mul_le_mul_left _ h₁
    _ = (q^2*F)*(16*W) := by rw [show (16:Nat) = 2*8 by decide]; ac_rfl
    _ ≤ (K*H)*(16*W) := Nat.mul_le_mul_right _ h₂
    _ = H*(16*K*W) := by ac_rfl

/-- The mixed row estimate once a bound for the odd projection fiber is
known. The row need not be primitive at any odd prime. -/
theorem mixed_projection (s : Nat → Bool) (hm : 2*m=2^e) (he : 4 ≤ e)
    (many : rounds (states m k)*requirement e k ≤ TMWindows.negatives s n)
    (p t : Point) (hp : mixed p)
    (C : Nat) (bound : ∀ y : R k × R k, (2*k+1)^2 *
      Fintype.card {X : Target k // TMOddFiber.act p X = y} ≤ C * Fintype.card (Target k)) :
    (2^e*(2*k+1))^2 * count n (fun w =>
       congr (2^e*(2*k+1)) (rows ((((List.range n).map s).zip w).reverse) p) t) ≤
    16*C*2^n := by
  have : Nonempty (Target k) := ⟨(input m k p hp).2⟩
  exact combine hm Fintype.card_pos (fiber_count s hm he many p t hp) (bound _)

/-- Actual signed row products modulo 2^e(2k+1), with an arbitrary odd
part dividing a power of B. The bound holds at every target row, after
the explicit negative-letter threshold, uniformly in all positive gaps. -/
theorem mixed_atom (s : Nat → Bool) (hm : 2*m=2^e) (he : 4 ≤ e)
    (hb : 1 ≤ B) (hq : 2*k+1 ∣ B^l)
    (many : rounds (states m k)*requirement e k ≤ TMWindows.negatives s n)
    (p t : Point) (hp : mixed p) :
    (2^e*(2*k+1))^2 * count n (fun w =>
      congr (2^e*(2*k+1)) (rows ((((List.range n).map s).zip w).reverse) p) t) ≤
    16*B*(Nat.gcd p.1.natAbs p.2.natAbs)^2 * 2^n := by
  have hn : p ≠ (0,0) := by
    intro eq
    subst p
    simp [mixed] at hp
  rw [Nat.mul_assoc 16 B]
  exact mixed_projection s hm he many p t hp _ (TMOddFiber.bound k B l hb hq p hn)

end TMProject
