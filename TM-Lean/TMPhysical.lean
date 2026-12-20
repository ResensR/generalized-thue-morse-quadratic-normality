import TMSegment
import TMPair

/-! The two endpoints in equation (11) are actual periodic points.
The same binary block is selected for both indices. -/
namespace TMPhysical
open TMProduct TMSegment TMConcrete TMWindows TMSelector TMEquation11
open TMError (sub add norm)
open TMLiftStep (den z)

def point (b : ℕ) (ε : ℕ → Bool) (k j : ℕ) :=
  z (X b k) (L b ε k) ((b:ℤ)^(2^k-j))

def modulus (b k : ℕ) := (den (X b k)).toNat

/-- Offset of the chosen block in ordinary digit positions. -/
def offset (k : ℕ) : List Bool → ℕ
  | [] => 0
  | c :: w => (if c then 2^(k+w.length) else 0) + offset k w

theorem position {k i : ℕ} (hi : i ≤ 2^k) (w : List Bool) :
    i + offset k w ≤ 2^(k+w.length) := by
  induction w with
  | nil => simpa [offset]
  | cons c w ih =>
    rw [offset,List.length_cons,← Nat.add_assoc k,pow_succ]
    split <;> omega

theorem index_eq (b : ℕ) {k i : ℕ} (hi : i ≤ 2^k) (w : List Bool) :
    index (X b k) ((b:ℤ)^(2^k-i)) w = (b:ℤ)^(2^(k+w.length)-(i+offset k w)) := by
  induction w with
  | nil => simp [index,offset]
  | cons c w ih =>
    have h := position hi w
    rw [index,ih,height_eq,List.length_cons,← Nat.add_assoc,pow_succ,offset]
    cases c <;> simp only [TMLiftStep.nextR, Bool.false_eq_true, ↓reduceIte,X]
    · rw [← pow_add]
      congr 1
      omega
    · congr 1
      omega

def close (b : ℕ) (ε : ℕ → Bool) (k l i j V : ℕ) (w : List Bool) :=
  ∃ e : TMKernel.Col, TMCrossing.Div (modulus b (k+l))
    (add (sub (point b ε (k+l) (i+offset k w)) (point b ε (k+l) (j+offset k w))) e) ∧
    2^(V+4)*TMError.norm e ≤ modulus b (k+l)

theorem margin {b k N i : ℕ} (hb : 2 ≤ b) (h : 3*N ≤ i) (hi : i ≤ 2^k) :
    (2:ℤ)^(3*N)*(b:ℤ)^(2^k-i) ≤ X b k := by
  have hb' : (2:ℤ) ≤ b := by exact_mod_cast hb
  calc
    _ ≤ (b:ℤ)^(3*N)*(b:ℤ)^(2^k-i) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by decide) hb' _) (by positivity)
    _ ≤ X b k := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by omega : (1:ℤ) ≤ b) (by omega : 3*N+(2^k-i) ≤ 2^k)

theorem physical {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k l i j V N : ℕ)
    (hn : negatives ε (k+l) = N) (hk : 2*k ≤ N) (large : 32*(V+1) ≤ N)
    (hi : 3*N ≤ i) (hi' : i ≤ 2^k) (hj : 3*N ≤ j) (hj' : j ≤ 2^k) :
    2^(V+1)*count l (close b ε k l i j V) ≤
      (16*V+42+2^(V+1)*indicator (nearGrid V (N/32) (modulus b k)
        (sub (point b ε k i) (point b ε k j)))) * 2^l := by
  have hx := X_ge hb k
  have hl := L_strict hb ε k
  have hneg : negatives ε k ≤ k := by
    clear * - ε k
    induction k with
    | zero => rfl
    | succ k ih => rw [negatives]; split <;> omega
  rw [TMChain.negatives_add] at hn
  have lev : TMLevels.level (segment ε k l) (segment ε k l).length =
      negatives (fun i => ε (k+i)) l := by rw [TMLevels.level,List.take_length,count_segment]
  have h := TMPair.from_prefix (segment ε k l) (X b k) (L b ε k)
    ((b:ℤ)^(2^k-i)) ((b:ℤ)^(2^k-j)) V N (by omega) hl.1.le hl.2
    (by positivity) (by positivity) (margin hb hi hi') (margin hb hj hj')
    (by omega) (by omega) large
  rw [denom,length_segment,height_eq] at h
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply count_mono
  intro w hw
  simp only [TMRaw.collide,TMPair.pair,TMPair.diff,output,amplitude_eq,length_segment,
    height_eq,index_eq b hi',index_eq b hj',hw,close,point,modulus]
  exact id

end TMPhysical
