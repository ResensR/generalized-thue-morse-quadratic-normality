import TMAligned
import TMReadout
import TMRunDigits
import Mathlib.Algebra.Order.Ring.Abs

/-!
# From an aligned digit approximation to the observed low coordinate

Signs are listed outermost first. The low bit of the block number is
applied first to the column. At the resulting readout the denominator
H of the digit test is D^(i+1), and the remaining multiplier is
D^(2^length-i-1). The witness k for the digit approximation is also
the integer witness for the small observed coordinate.
-/

namespace TMBlockOutput
open TMConcrete TMAligned
open TMLiftStep (den z nextR)
open TMGeometry (block)

theorem height_pow (D : Int) (n : Nat) : height D n = D^(2^n : Nat) := by
  induction n with
  | zero => simp [height]
  | succ n ih => rw [height, ih, Nat.pow_succ, Int.pow_mul]

private theorem shifted_height (D : Int) (n : Nat) :
    height D (n+1) = height (D^2) n := by
  rw [height_pow, height_pow, Nat.pow_succ', Int.pow_mul]

theorem index_snoc (D r : Int) (w : List Bool) (c : Bool) :
    index D r (w ++ [c]) = index (D^2) (nextR c D r) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append,index,List.length_append,List.length_singleton,
      shifted_height,ih,index]

private theorem index_factor (D r : Int) (w : List Bool) :
    index D r w = index D 1 w * r := by
  induction w with
  | nil => simp [index]
  | cons a w ih =>
    cases a <;> simp [index,nextR,ih,Int.mul_assoc]

private theorem block_index (w : List Bool) (D : Int) (i : Nat) (hi : i < 2^w.length) :
    index D 1 ((block w i).map Prod.snd).reverse = D^(2^w.length-i-1 : Nat) := by
  induction w generalizing D i with
  | nil =>
    have he : i = 0 := by simpa using hi
    simp [he,block,index]
  | cons a w ih =>
    rw [List.length_cons,Nat.two_pow_succ] at hi ⊢
    have hj : i/2 < 2^w.length := by omega
    rw [block,List.map_cons,List.reverse_cons,index_snoc,
      show (i:Int)/2=↑(i/2 : Nat) by omega, index_factor, ih _ _ hj, ← Int.pow_mul]
    by_cases hb : (i:Int)%2=1
    · have hq : 2*(2^w.length-i/2-1) = 2^w.length+2^w.length-i-1 := by omega
      simp [hb,nextR,hq]
    · have hq : 2*(2^w.length-i/2-1)+1 = 2^w.length+2^w.length-i-1 := by omega
      rw [← hq, Int.pow_succ]
      simp [hb,nextR]

theorem path_index (s : List Bool) (D : Int) (i : Nat) (hi : i < 2^s.length) :
    index D 1 (path s i) = D^(2^s.length-i-1 : Nat) := by
  simpa only [path, List.length_reverse] using
    block_index s.reverse D i (by simpa only [List.length_reverse] using hi)

theorem index_product (s : List Bool) (D : Int) (i : Nat) (hi : i < 2^s.length) :
    D^(i+1) * index D 1 (path s i) = height D s.length := by
  rw [path_index s D i hi, ← Int.pow_add, height_pow]
  congr 1
  omega

/-- Exact residual before the absolute-value estimate. -/
theorem low_identity (s : List Bool) (D L h k : Int) (i : Nat) (hi : i < 2^s.length) :
    let Q := den (height D s.length)
    let P := (amplitude D L s)^2
    D^(i+1) * (h*(obs D L 1 s 0 (path s i)).2 - Q*k) =
      Q*(h*P-k*D^(i+1)) - h*P := by
  dsimp only
  rw [output]
  have hlow := TMReadout.low_exact (L := amplitude D L s)
    (U := 0) (V := (amplitude D L s)^2) (index_product s D i hi) (by simp)
  rw [Int.mul_zero, Int.mul_zero] at hlow
  grind

private theorem clear_bound {D X Q P h k : Int} {i : Nat}
    (hD : 2 ≤ D) (hp : 0 ≤ P) (hpq : P ≤ Q)
    (he : D^(i+1)*X = Q*(h*P-k*D^(i+1))-h*P)
    (ha : |h*P-k*D^(i+1)| ≤ D^i) :
    D.toNat * X.natAbs ≤ (1+h.natAbs)*Q.natAbs := by
  have hpq' : P.natAbs ≤ Q.natAbs := by omega
  have ha' : (h*P-k*D^(i+1)).natAbs ≤ D.natAbs^i := by
    rw [Int.abs_eq_natAbs] at ha
    have hx := Int.natAbs_pow D i
    omega
  have htotal := Int.natAbs_sub_le (Q*(h*P-k*D^(i+1))) (h*P)
  rw [← he, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul] at htotal
  have hd : 0 < D.natAbs^i := Nat.pow_pos (by omega)
  have hsecond := Nat.le_trans (Nat.mul_le_mul_left h.natAbs hpq')
    (Nat.le_mul_of_pos_left _ hd)
  have ht := Nat.le_trans htotal (Nat.add_le_add (Nat.mul_le_mul_left _ ha') hsecond)
  rw [show D.toNat = D.natAbs by omega]
  apply Nat.le_of_mul_le_mul_left (c := D.natAbs^i) _ hd
  rw [← Nat.mul_assoc, ← Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_add,
    Nat.mul_comm _ Q.natAbs]
  exact ht

theorem output_small (s : List Bool) {D L h : Int} {i : Nat}
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1) (hi : i < 2^s.length)
    (ha : ∃ k : Int, |h*(amplitude D L s)^2 - k*D^(i+1)| ≤ D^i) :
    outputSmall s D L h i (1+h.natAbs) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨lo,up⟩ := amplitude_bounds s hD h0 hL
  have hpq : (amplitude D L s)^2 ≤ den (height D s.length) := by
    unfold den
    rw [pow_two,pow_two]
    exact Int.mul_le_mul up up lo (by omega)
  unfold outputSmall small
  rw [denom_eq s D hD]
  exact ⟨k, clear_bound hD (Int.sq_nonneg _) hpq (low_identity s D L h k i hi) hk⟩

/-- A full extreme run supplies *both* observations at the same scale.
No sign constraint or positivity hypothesis on h is needed. -/
theorem adjacent (s : List Bool) {b H : Nat} {L h : Int}
    (hb : 2 ≤ b) (hH : 0 < H) (h0 : 0 ≤ L) (hL : L ≤ (b:Int)^H-1)
    (hr : TMRunDigits.LongRun b H (2^s.length*H)
      (h*(amplitude ((b:Int)^H) L s)^2)) :
    ∃ i : Nat, i+1 < 2^s.length ∧
      outputSmall s ((b:Int)^H) L h i (1+h.natAbs) ∧
      outputSmall s ((b:Int)^H) L h ((i:Int)+1) (1+h.natAbs) := by
  obtain ⟨i,hi,k,k',hk,hk'⟩ := TMRunDigits.aligned b H _ _ hb hH hr
  have hi' : i+2 ≤ 2^s.length := Nat.le_of_mul_le_mul_right hi hH
  have hD : 2 ≤ (b:Int)^H := by
    have hu := pow_le_pow_right₀ (by omega : 1 ≤ (b:Int)) hH
    rw [pow_one] at hu
    omega
  have hex (n : Nat) : (b:Int)^(n*H) = ((b:Int)^H)^n := by
    rw [Nat.mul_comm, Int.pow_mul]
  rw [hex,hex] at hk hk'
  refine ⟨i,hi',output_small s hD h0 hL (by omega) ⟨k,hk⟩,?_⟩
  simpa only [Int.natCast_add, Int.natCast_one] using
    output_small s (i:=i+1) hD h0 hL hi' ⟨k',hk'⟩

end TMBlockOutput
