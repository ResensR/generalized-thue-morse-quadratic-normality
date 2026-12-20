import TMReadout
import TMRunDigits
import TMEquation11

/-!
# Two near-grid observations force a long extreme block (§5.3)

The same arbitrary translate w is used at both indices and cancels
exactly. No assumptions on the other observations or on the signs are
needed. The radius exponent R is general; take R = N/32 as in (11).
-/

namespace TMClosePair
open TMKernel (Col)
open TMError (sub scale norm)
open TMLiftStep (den z)
open TMRunDigits (LongRun)
open TMEquation11 (nearGrid)

def point (b J : Nat) (L : Int) (i : Nat) : Col :=
  z ((b:Int)^J) L ((b:Int)^(J-i))

/-- Keep only the low coordinate of the grid witness. -/
private theorem second {V R : Nat} {x w : Col} {Q : Int} (hQ : 0 < Q)
    (h : nearGrid V R Q.toNat (sub x w)) :
    ∃ p : Int, (2:Int)^R * |(2:Int)^V * (x.2-w.2) - Q*p| ≤ (2:Int)^V*Q := by
  obtain ⟨p,hp⟩ := h
  have ht := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) hp
  have hi := Int.ofNat_le.mpr ht
  simp only [sub,scale,Int.natCast_mul,Int.natCast_pow,Int.natCast_natAbs,
    Int.toNat_of_nonneg (le_of_lt hQ)] at hi
  exact ⟨p.2, hi⟩

theorem cancel_translate {V R : Nat} {x y w : Col} {Q : Int} (hQ : 0 < Q)
    (hx : nearGrid V R Q.toNat (sub x w))
    (hy : nearGrid V R Q.toNat (sub y w)) :
    ∃ a : Int, (2:Int)^R * |(2:Int)^V * (y.2-x.2) - Q*a| ≤ 2*(2:Int)^V*Q := by
  obtain ⟨p,hp⟩ := second hQ hx
  obtain ⟨q,hq⟩ := second hQ hy
  refine ⟨q-p,?_⟩
  rw [show (2:Int)^V*(y.2-x.2)-Q*(q-p) =
    ((2:Int)^V*(y.2-w.2)-Q*q) - ((2:Int)^V*(x.2-w.2)-Q*p) by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (Int.pow_nonneg (by decide)))
  rw [mul_add]
  exact le_trans (add_le_add hq hp) (le_of_eq (by ring))

/-- Exact low readout with the full square as the representative modulo b^i. -/
theorem point_low (b J : Nat) (L : Int) (i : Nat) (hi : i ≤ J) :
    (b:Int)^i*(point b J L i).2 = (den ((b:Int)^J)-1)*L^2 := by
  have hr : (b:Int)^i*(b:Int)^(J-i)=(b:Int)^J := by
    rw [← Int.pow_add,Nat.add_sub_of_le hi]
  have ht := TMReadout.low_exact (L:=L) (U:=0) (V:=L^2) hr (by simp)
  unfold point
  rw [Int.mul_zero,Int.mul_zero] at ht
  grind

theorem point_difference (b J : Nat) (L : Int) (i u : Nat)
    (hu : u ≤ i) (hi : i ≤ J) :
    (b:Int)^i*((point b J L (i-u)).2-(point b J L i).2) =
      ((b:Int)^u-1)*(den ((b:Int)^J)-1)*L^2 := by
  rw [mul_sub, point_low b J L i hi]
  have h : (b:Int)^i = (b:Int)^u*(b:Int)^(i-u) := by
    rw [← pow_add,Nat.add_sub_of_le hu]
  rw [h,mul_assoc,point_low b J L (i-u) (by omega)]
  ring

/-- A, K, T and B stand for 2^R, 2^V, b^i and b^u. Multiplication
by Q clears the denominator, and Q > 0 allows cancellation at the end. -/
private theorem transfer {A K T B Q P x a : Int}
    (ha : 0 ≤ A) (hk : 0 ≤ K) (ht : 0 ≤ T) (hb : 1 ≤ B)
    (hq : 0 < Q) (hp : 0 ≤ P) (hpq : P ≤ Q) (hab : A*B ≤ T)
    (hx : A*|K*x-Q*a| ≤ 2*K*Q)
    (he : T*x=(B-1)*(Q-1)*P) :
    A*|K*(B-1)*P-a*T| ≤ 3*K*T := by
  let Y := K*(B-1)*P
  have hY : 0 ≤ Y := mul_nonneg (mul_nonneg hk (by omega)) hp
  have heq : Q*(Y-a*T) = T*(K*x-Q*a) + Y := by
    unfold Y
    grind
  have hsmall : A*(B-1) ≤ T := by rw [mul_sub,mul_one]; omega
  have hnoise : A*Y ≤ K*T*Q := by
    rw [show A*Y=K*(A*(B-1))*P by unfold Y; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsmall hk) hpq hp (mul_nonneg hk ht)
  change A*|Y-a*T| ≤ _
  apply le_of_mul_le_mul_left _ hq
  calc
    Q*(A*|Y-a*T|) = A*|Q*(Y-a*T)| := by rw [abs_mul,abs_of_pos hq]; ring
    _ ≤ A*(|T*(K*x-Q*a)| + |Y|) := by
      rw [heq]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) ha
    _ = T*(A*|K*x-Q*a|)+A*Y := by
      rw [abs_mul,abs_of_nonneg ht,abs_of_nonneg hY]; ring
    _ ≤ T*(2*K*Q)+K*T*Q := add_le_add (mul_le_mul_of_nonneg_left hx ht) hnoise
    _ = Q*(3*K*T) := by ring

theorem close_pair {b J V R H i u : Nat} {L : Int} {w : Col}
    (hb : 2 ≤ b) (hJ : 0 < J) (h0 : 0 ≤ L) (hL : L ≤ (b:Int)^J-1)
    (hu : u ≤ i) (hi : i ≤ J) (hl : R ≤ i-u) (hs : 3*H ≤ i)
    (ht : 8*2^V*b^(3*H) ≤ 2^R)
    (ha : nearGrid V R (den ((b:Int)^J)).toNat (sub (point b J L i) w))
    (hc : nearGrid V R (den ((b:Int)^J)).toNat (sub (point b J L (i-u)) w)) :
    LongRun b H J ((2:Int)^V*((b:Int)^u-1)*L^2) := by
  have hbone : 1 ≤ (b:Int) := by omega
  have hD : 2 ≤ (b:Int)^J := by
    have hh := pow_le_pow_right₀ hbone hJ
    rw [pow_one] at hh
    omega
  have hQ := TMReadout.den_pos hD
  have hpq : L^2 ≤ den ((b:Int)^J) := by
    unfold den
    rw [pow_two,pow_two]
    exact mul_le_mul hL hL h0 (by omega)
  have hab : (2:Int)^R*(b:Int)^u ≤ (b:Int)^i := by
    have h1 := pow_le_pow_left₀ (by decide : (0:Int) ≤ 2) (by omega : (2:Int) ≤ b) R
    have h2 := pow_le_pow_right₀ hbone hl
    apply le_trans (mul_le_mul_of_nonneg_right (le_trans h1 h2)
      (Int.pow_nonneg (m:=u) (by omega : 0 ≤ (b:Int))))
    rw [← pow_add, Nat.sub_add_cancel hu]
  obtain ⟨a,ha'⟩ := cancel_translate hQ ha hc
  have hb0 := Int.natCast_nonneg b
  have bound := transfer (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by decide))
    (Int.pow_nonneg hb0) (one_le_pow₀ hbone) hQ (Int.sq_nonneg L) hpq hab
    ha' (point_difference b J L i u hu hi)
  refine ⟨i-3*H,3*H,le_rfl,by omega,a,?_⟩
  rw [Nat.sub_add_cancel hs]
  apply le_of_mul_le_mul_left _ (Int.pow_pos (m:=R) (by decide : (0:Int)<2))
  apply le_trans bound
  have ht' : (3:Int)*2^V*(b:Int)^(3*H) ≤ 2^R := by
    have ht₃ : 3*2^V*b^(3*H) ≤ 2^R :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 3 ≤ 8))) ht
    simpa using Int.ofNat_le.mpr ht₃
  have hmul := mul_le_mul_of_nonneg_right ht' (Int.pow_nonneg (m:=i-3*H) hb0)
  rw [mul_assoc ((3:Int)*2^V),← pow_add,Nat.add_sub_of_le hs] at hmul
  exact hmul

end TMClosePair
