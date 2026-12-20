import TMSeries

/-!
# Low-digit representatives and quadratic reduction

No inverse modulo a power of the base is assumed for the denominator.
The congruence on z is preserved after clearing all denominators, with
an explicit multiple of the modulus accounting for the carry.
-/
namespace TMLowForm
open TMProduct TMSeries Finset

def raw (b : ℕ) (ε : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ j ∈ range n, (digit ε j:ℤ)*(b:ℤ)^j

theorem coherent (b : ℕ) (ε : ℕ → Bool) {n m : ℕ} (h : n ≤ m) :
    (b:ℤ)^n ∣ raw b ε m - raw b ε n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold raw
  rw [sum_range_add,add_sub_cancel_left]
  refine Finset.dvd_sum (fun i _ => ?_)
  rw [pow_add]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem polynomial_coherent (b : ℕ) (ε : ℕ → Bool) (A B C : ℤ) {n m : ℕ} (h : n ≤ m) :
    (b:ℤ)^n ∣ (A*raw b ε m^2+B*raw b ε m+C) - (A*raw b ε n^2+B*raw b ε n+C) := by
  rw [show ∀ x y : ℤ, (A*x^2+B*x+C)-(A*y^2+B*y+C) =
    (x-y)*(A*(x+y)+B) by intros; ring]
  exact dvd_mul_of_dvd_left (coherent b ε h) _

variable {b : ℕ}

theorem raw_bounds (hb : 2 ≤ b) (ε : ℕ → Bool) (n : ℕ) :
    0 ≤ raw b ε n ∧ raw b ε n < (b:ℤ)^n := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    rw [show raw b ε (n+1) = raw b ε n + digit ε n * (b:ℤ)^n by
      simp [raw,sum_range_succ],pow_succ]
    have hhi : (2:ℤ) ≤ b := by omega
    have hd : (digit ε n:ℤ) ≤ 1 := by unfold digit; split <;> simp
    have hp : 0 ≤ (b:ℤ)^n := by positivity
    have hh := mul_le_mul_of_nonneg_left hhi hp
    have ht := mul_le_mul_of_nonneg_right hd hp
    have hz : 0 ≤ (digit ε n:ℤ)*(b:ℤ)^n := by positivity
    omega

theorem signed (b : ℕ) (ε : ℕ → Bool) (k : ℕ) :
    2*((b:ℤ)-1)*raw b ε (2^k) =
      X b k - 1 - ((b:ℤ)-1)*t ε (2^k-1)*L b ε k := by
  have rev : t ε (2^k-1) * L b ε k =
      (∑ j ∈ range (2^k), (b:ℤ)^j) - 2 * raw b ε (2^k) := by
    rw [L_reversed,← mul_assoc,← sq,t_sq,one_mul,raw,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have hd : t ε j = 1 - 2*(digit ε j:ℤ) := by exact_mod_cast t_digit ε j
    rw [hd]
    ring
  rw [mul_assoc ((b:ℤ)-1),rev,X,← geom_sum_mul]
  ring

private theorem rearrange (A B C D R x y s ℓ z u : ℤ)
    (hs : |s| = 1) (hx : 2*R*x = y-1-R*s*ℓ)
    (hz : D*z-(A*x^2+B*x+C) = y*u) :
    (2*R)^2*D*z =
      A*R^2*ℓ^2 + 2*R*(A-R*B)*s*ℓ + (A-2*R*B+(2*R)^2*C) +
      y*(A*(y-2-2*R*s*ℓ) + 2*R*B + (2*R)^2*u) := by
  have eq : D*z = A*x^2+B*x+C+y*u := by omega
  rw [mul_assoc,eq]
  calc
    _ = A*(2*R*x)^2 + 2*R*B*(2*R*x)+(2*R)^2*C+(2*R)^2*y*u := by ring
    _ = _ := by
      rw [hx]
      rcases eq_or_eq_neg_of_abs_eq (show |s| = |(1:ℤ)| by simpa using hs) with h|h <;>
        rw [h] <;> ring

theorem reduce (hb : 2 ≤ b) (A B C D : ℤ) (ha : A ≠ 0) :
    ∃ A' B' C' D' : ℤ, A' ≠ 0 ∧ ∀ (ε : ℕ → Bool) (k : ℕ) (z : ℤ),
      (X b k ∣ D*z-(A*raw b ε (2^k)^2+B*raw b ε (2^k)+C)) →
      ∃ s u : ℤ, |s|=1 ∧ D'*z=A'*L b ε k^2 + B'*s*L b ε k + C' + X b k*u := by
  let R := (b:ℤ)-1
  refine ⟨A*R^2,2*R*(A-R*B),A-2*R*B+(2*R)^2*C,(2*R)^2*D,
    mul_ne_zero ha (pow_ne_zero _ (by unfold R; omega)),?_⟩
  rintro ε k z ⟨u,hu⟩
  have hs : |t ε (2^k-1)|=1 := by
    rcases t_cases ε (2^k-1) with h|h <;> simp [h]
  exact ⟨_,_,hs,rearrange A B C D R _ _ _ _ z u hs (signed b ε k) hu⟩

end TMLowForm
