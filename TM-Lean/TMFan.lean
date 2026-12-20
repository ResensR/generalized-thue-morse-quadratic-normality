import TMGeometry
import TMScalar

/-!
# Final directions and scalars in §4.3

The final e branches are parametrized by an integer modulo 2^e. Signs
are in the order of TMGeometry.block: the first listed sign acts last
on the row. Each starting row need only be on the vertical axis modulo
2^e and can depend on both indices.
-/

namespace TMFan
open TMGeometry
open TMScalar (axis)

def residue (e : Nat) (p : Point) : Point := (p.1 % 2^e, p.2 % 2^e)

theorem residue_eq (e : Nat) (p q : Point) :
    residue e p = residue e q ↔
    (2:Int)^e ∣ p.1-q.1 ∧ (2:Int)^e ∣ p.2-q.2 := by
  simp only [residue, Prod.mk.injEq, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.dvd_iff_emod_eq_zero]

theorem block_signs (s : List Bool) (i : Int) :
    (block s i).map Prod.fst = s := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih => simp [block, ih]

theorem axis_mixed {e : Nat} {p : Point} {u : Int} (he : 0 < e)
    (h : axis e p u) (hu : u%2=1) : mixed p := by
  have hd : (2:Int) ∣ (2:Int)^e := by
    cases e with
    | zero => omega
    | succ e => rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
  have ha := Int.dvd_trans hd h.1
  have hb := Int.dvd_trans hd h.2
  unfold mixed
  omega

private theorem determinant_zero {p q : Point} {e : Nat} (h : residue e p = residue e q) :
    (2:Int)^e ∣ det p q := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := (residue_eq e p q).mp h
  exact ⟨i*q.2-j*q.1, by unfold det; grind⟩

private theorem odd_cancel {e : Nat} {u b : Int} (hu : u%2=1)
    (h : (2:Int)^e ∣ u*b) : (2:Int)^e ∣ b := by
  induction e generalizing b with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ, Int.mul_comm _ 2] at h
    have hd : 2 ∣ u*b := Int.dvd_trans (Int.dvd_mul_right _ _) h
    rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod, hu] at hd
    have hb : 2 ∣ b := by omega
    obtain ⟨t,rfl⟩ := hb
    rw [Int.mul_left_comm, Int.mul_dvd_mul_iff_left (by decide : (2:Int) ≠ 0)] at h
    rw [Int.pow_succ, Int.mul_comm _ 2]
    exact Int.mul_dvd_mul_left _ (ih h)

private def lin (a b : Int) (p q : Point) : Point :=
  (a*p.1+b*q.1, a*p.2+b*q.2)

private theorem linear (w : Word) (a b : Int) (p q : Point) :
    rows w (lin a b p q) = lin a b (rows w p) (rows w q) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨s,r⟩ := c
    simp only [rows, ih]
    cases r <;> simp [rowStep,lin] <;> grind

/-- Any lift gives a multiple of the same reference direction, plus
an integral multiple of the modulus. -/
private theorem lift_axis {e : Nat} {p : Point} {u : Int} (h : axis e p u) (w : Word) :
    ∃ r, rows w p = lin u ((2:Int)^e) (rows w (0,1)) r := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  have hp : p = lin u ((2:Int)^e) (0,1) (i,j) := by
    apply Prod.ext <;> simp [lin] <;> omega
  exact ⟨rows w (i,j), by rw [hp, linear]⟩

theorem fixed_direction (w : Word) {e : Nat} {p q : Point} {u v : Int}
    (hp : axis e p u) (hq : axis e q v) :
    residue e (rows w p) = residue e (rows w q) ↔ (2:Int)^e ∣ u-v := by
  obtain ⟨r,hr⟩ := lift_axis hp w
  obtain ⟨t,ht⟩ := lift_axis hq w
  have hm := row_mixed w (0,1) (by unfold mixed; decide)
  rw [residue_eq, hr, ht]
  generalize rows w (0,1) = z at *
  simp only [lin, mixed] at *
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    apply odd_cancel hm
    exact ⟨a+b-r.1-r.2+t.1+t.2, by grind⟩
  · rintro ⟨a,ha⟩
    exact ⟨⟨a*z.1+r.1-t.1, by grind⟩, ⟨a*z.2+r.2-t.2, by grind⟩⟩

theorem block_eq (s : List Bool) (i j : Int) (h : (2:Int)^s.length ∣ i-j) :
    block s i = block s j := by
  have hm : mixed (0,1) := by unfold mixed; decide
  have hs := (block_signs s i).trans (block_signs s j).symm
  apply row_separation _ _ _ _ hm hm hs
  have hl : (block s i).length = s.length := by
    rw [← List.length_map (f := Prod.fst), block_signs]
  rw [hl]
  exact (block_congruence s i j _ _ hm hm s.length (by omega)).mpr h

/-- The output residue determines the block index and the vertical scalar
exactly modulo the same power of two. Includes the trivial modulus. -/
theorem fan_iff (s : List Bool) (i j : Int) {p q : Point} {u v : Int}
    (hp : axis s.length p u) (hq : axis s.length q v) (hu : u%2=1) (hv : v%2=1) :
    residue s.length (rows (block s i) p) = residue s.length (rows (block s j) q) ↔
    (2:Int)^s.length ∣ i-j ∧ (2:Int)^s.length ∣ u-v := by
  constructor
  · intro h
    have hij : (2:Int)^s.length ∣ i-j := by
      by_cases he : 0 < s.length
      · exact (block_congruence s i j _ _ (axis_mixed he hp hu) (axis_mixed he hq hv)
          s.length (by omega)).mp (determinant_zero h)
      · simp [show s.length=0 by omega]
    rw [block_eq s i j hij] at h
    exact ⟨hij, (fixed_direction _ hp hq).mp h⟩
  · rintro ⟨hij, huv⟩
    rw [block_eq s i j hij]
    exact (fixed_direction _ hp hq).mpr huv

private theorem fin_eq {e : Nat} (i j : Fin (2^e))
    (h : (2:Int)^e ∣ (i.val:Int) - j.val) : i = j := by
  have hi : (i.val:Int) < 2^e := by simpa using (Int.ofNat_lt.mpr i.isLt)
  have hj : (j.val:Int) < 2^e := by simpa using (Int.ofNat_lt.mpr j.isLt)
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp h)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hi,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hj] at eq
  exact Fin.ext (by omega)

/-- An arbitrary family of pairwise distinct odd scalars modulo 2^e gives
a product-sized family of actual output residues. The chosen integer lifts
may even depend on the direction index. -/
theorem fan_injective {α : Type} (s : List Bool) (u : α → Int)
    (p : α → Fin (2^s.length) → Point)
    (ha : ∀ a i, axis s.length (p a i) (u a))
    (ho : ∀ a, u a % 2 = 1)
    (hs : ∀ a b, (2:Int)^s.length ∣ u a-u b → a=b) :
    Function.Injective (fun z : α × Fin (2^s.length) =>
      residue s.length (rows (block s z.2.val) (p z.1 z.2))) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hpair := (fan_iff s i.val j.val (ha a i) (ha b j) (ho a) (ho b)).mp h
  exact Prod.ext (hs a b hpair.2) (fin_eq i j hpair.1)

private theorem odd_scalar (w : List Bool) (hw : 4 ≤ w.length)
    (hg : TMScalar.good w) : TMScalar.scalar true w % 2 = 1 := by
  rcases TMScalar.scalar_exact w hw hg with ⟨i,hi⟩ | ⟨i,hi⟩ <;> omega

private theorem odd_iterate (a u : Int) (ha : a % 2 = 1) (hu : u % 2 = 1) (i : Nat) :
    a^i*u % 2 = 1 := by
  induction i with
  | zero => simpa using hu
  | succ i ih => rw [Int.pow_succ, Int.mul_comm (a^i), Int.mul_assoc,
      Int.mul_emod, ha, ih]; decide

/-- In particular, the repeated scalar slots of TMScalar followed by all e
free branches produce at least 2^(e-3) * 2^e different reductions at the
same final time, for e ≥ 4. -/
theorem play_fan (s w : List Bool) (ws : List (List Bool)) (p : Point) (u : Int)
    (he : 4 ≤ s.length) (hw : s.length ≤ w.length) (hg : TMScalar.good w)
    (ha : axis s.length p u) (hu : u % 2 = 1)
    (hs : TMScalar.slots s.length (TMScalar.scalar true w) ws)
    (hl : 2^(s.length-3) ≤ ws.length) :
    Function.Injective (fun z : Fin (2^(s.length-3)) × Fin (2^s.length) =>
      residue s.length (rows (block s z.2.val) (TMScalar.play z.1.val ws p))) := by
  apply fan_injective s (fun i : Fin (2^(s.length-3)) => TMScalar.scalar true w ^ i.val * u)
    (fun i _ => TMScalar.play i.val ws p)
  · intro a _
    exact TMScalar.play_axis ha hs (Nat.le_trans (Nat.le_of_lt a.isLt) hl)
  · intro a
    exact odd_iterate _ _ (odd_scalar w (by omega) hg) hu a.val
  · intro a b h
    rcases Nat.lt_trichotomy a.val b.val with hab | hab | hab
    · apply False.elim
      apply TMScalar.scalar_separation w _ _ _ u he hw hg hu hab b.isLt
      obtain ⟨k,hk⟩ := h
      exact ⟨-k, by rw [Int.mul_neg]; omega⟩
    · exact Fin.ext hab
    · exact False.elim (TMScalar.scalar_separation w _ _ _ u he hw hg hu hab a.isLt h)

end TMFan
