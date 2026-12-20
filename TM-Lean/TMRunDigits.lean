import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Two aligned scales from an extreme string of base-b digits (§5.1)

Euclidean digits are numbered from the units place and make sense even
for a negative integer. For a run of maximal digits the witness uses a
carry into the next place. Both aligned approximations have the very same
multiple as their center.
-/

namespace TMRunDigits

def digit (b : ℕ) (y : ℤ) (n : ℕ) : ℤ := (y / (b:ℤ)^n) % (b:ℤ)

def Extreme (b j ℓ : ℕ) (y : ℤ) : Prop :=
  (∀ t : ℕ, t < ℓ → digit b y (j+t) = 0) ∨
  (∀ t : ℕ, t < ℓ → digit b y (j+t) = (b:ℤ)-1)

def LongRun (b H M : ℕ) (y : ℤ) : Prop :=
  ∃ j ℓ : ℕ, 3*H ≤ ℓ ∧ j+ℓ ≤ M ∧ ∃ a : ℤ, |y-a*(b:ℤ)^(j+ℓ)| ≤ (b:ℤ)^j

private theorem fixed_center (b j ℓ : ℕ) (y c : ℤ)
    (h : ∀ t : ℕ, t < ℓ → digit b y (j+t) = c*((b:ℤ)-1)) :
    (y/(b:ℤ)^j+c)*(b:ℤ)^j = (y/(b:ℤ)^(j+ℓ)+c)*(b:ℤ)^(j+ℓ) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [ih (fun t ht => h t (by omega))]
    have ht := h ℓ (by omega)
    unfold digit at ht
    have hn : 0 ≤ (b:ℤ)^(j+ℓ) := Int.pow_nonneg (Int.natCast_nonneg _)
    have hz := Int.emod_add_mul_ediv (y/(b:ℤ)^(j+ℓ)) (b:ℤ)
    rw [ht,Int.ediv_ediv_of_nonneg hn,←Int.pow_succ] at hz
    rw [←hz]
    rw [show j+ℓ.succ=j+ℓ+1 by omega, Int.pow_succ]
    ring

theorem witness (b j ℓ : ℕ) (y : ℤ) (hb : 2 ≤ b) (h : Extreme b j ℓ y) :
    ∃ a : ℤ, |y-a*(b:ℤ)^(j+ℓ)| ≤ (b:ℤ)^j := by
  have hp : 0 < (b:ℤ)^j := Int.pow_pos (by omega)
  have hr := Int.emod_nonneg y (ne_of_gt hp)
  have hl := Int.emod_lt_of_pos y hp
  have he := Int.ediv_mul_add_emod y ((b:ℤ)^j)
  rcases h with hz | hm
  · have hv := fixed_center b j ℓ y 0 (by simpa using hz)
    refine ⟨y/(b:ℤ)^(j+ℓ)+0,?_⟩
    rw [←hv,add_zero,abs_le]
    omega
  · have hv := fixed_center b j ℓ y 1 (by simpa using hm)
    refine ⟨y/(b:ℤ)^(j+ℓ)+1,?_⟩
    rw [←hv,add_mul,one_mul,abs_le]
    omega

theorem extreme_long (b H M j ℓ : ℕ) (y : ℤ) (hb : 2 ≤ b) (hlen : 3*H ≤ ℓ)
    (hbound : j+ℓ ≤ M) (h : Extreme b j ℓ y) : LongRun b H M y :=
  ⟨j,ℓ,hlen,hbound,witness b j ℓ y hb h⟩

theorem aligned (b H M : ℕ) (y : ℤ) (hb : 2 ≤ b) (hH : 0 < H)
    (hr : LongRun b H M y) :
    ∃ i : ℕ, (i+2)*H ≤ M ∧ ∃ k k' : ℤ,
      |y-k*(b:ℤ)^((i+1)*H)| ≤ (b:ℤ)^(i*H) ∧
      |y-k'*(b:ℤ)^((i+2)*H)| ≤ (b:ℤ)^((i+1)*H) := by
  obtain ⟨j,ℓ,hlen,hbound,a,ha⟩ := hr
  let i := j/H+1
  have left : j ≤ i*H := by
    unfold i
    rw [Nat.mul_comm]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ j hH)
  have right : (i+2)*H ≤ j+ℓ := by
    unfold i
    have := Nat.div_mul_le_self j H
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have middle : (i+1)*H ≤ (i+2)*H := Nat.mul_le_mul_right _ (by omega)
  have left' : j ≤ (i+1)*H := left.trans (Nat.mul_le_mul_right _ (by omega))
  let k (m : ℕ) := a*(b:ℤ)^(j+ℓ-m)
  have eq (m : ℕ) (hm : m ≤ j+ℓ) : k m*(b:ℤ)^m = a*(b:ℤ)^(j+ℓ) := by
    unfold k
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hm]
  refine ⟨i,right.trans hbound,k ((i+1)*H),k ((i+2)*H),?_,?_⟩
  · rw [eq _ (middle.trans right)]
    exact ha.trans (pow_le_pow_right₀ (by omega) left)
  · rw [eq _ right]
    exact ha.trans (pow_le_pow_right₀ (by omega) left')

end TMRunDigits
