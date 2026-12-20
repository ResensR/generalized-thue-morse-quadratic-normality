import TMAppendix
import TMNoRun
import TMExclude

/-!
# Explicit logarithmic bound for extreme runs (Appendix B)

The integer k in the final bound is the binary logarithm of the digit
budget 2^k. No asymptotic threshold is required.
-/

namespace TMLogRun
open TMProduct TMRunDigits

variable {b : ℕ}

private def T (h r : ℕ) := h * (2 * 3^r * 3^r)
private def E (h r : ℕ) := 2 * 3^r * (1+h + 8*3^r*h)

private theorem errors (h r : ℕ) (hh : 1 ≤ h) : E h r ≤ 10*T h r := by
  have h₁ : h ≤ 3^r*h := Nat.le_mul_of_pos_left _ (by positivity)
  calc
    _ ≤ 2 * 3^r * (10*3^r*h) := by
      unfold E
      apply Nat.mul_le_mul_left
      rw [Nat.mul_assoc 8, Nat.mul_assoc 10]
      omega
    _ = _ := by unfold T; ring

private theorem log_T (h r : ℕ) : T h r ≤ 2^(2+4*r+Nat.log 2 h) := by
  have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le
  have h₃ : 3^r ≤ 2^(2*r) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    T h r ≤ 2^(Nat.log 2 h + 1) * (2 * 2^(2*r) * 2^(2*r)) :=
      Nat.mul_le_mul hh (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) h₃)
    _ = 2^(2+4*r+Nat.log 2 h) := by
      rw [← pow_succ',← pow_add,← pow_add]
      congr 1
      omega

def constant (b R C : ℕ) := C * (32*b^4*(b+4096)^(5*2^R))

private theorem compare (hb : 2 ≤ b) (ε : ℕ → Bool) (R : ℕ)
    (hR : ∀ n : ℕ, ∃ l, n ≤ l ∧ l < n+R ∧ ε (l+1) = true)
    (k C U : ℕ) (m j : ℤ) (hm : m ≠ 0) (hu : |m| ≤ (U:ℤ))
    (he : |(m:ℝ) * τ b ε ^ 2 - j| ≤ (C:ℝ)*U/(X b k:ℝ)) :
    b^(2^k) ≤ constant b R C * U^(5*2^R+1) := by
  have hlow := TMAppendix.bounded_gaps hb ε R hR m j hm
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hx0 : 0 < (X b k:ℝ) := by linarith [X_two hb k]
  have hm0 : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hu' : |(m:ℝ)| ≤ (U:ℝ) := by exact_mod_cast hu
  have hm' : 0 < |(m:ℝ)| := by linarith
  have h := (div_le_div_iff₀ (by positivity) hx0).mp (hlow.trans he)
  have hx : (X b k:ℝ) ≤ (C:ℝ) * (32*(b:ℝ)^4*((b:ℝ)+4096)^(5*2^R)) *
      (U:ℝ)^(5*2^R+1) := by
    calc
      _ ≤ |(m:ℝ)| * (X b k:ℝ) := le_mul_of_one_le_left hx0.le hm0
      _ ≤ _ := h
      _ ≤ (C:ℝ)*U * (32*(b:ℝ)^4 * (((b:ℝ)+4096)*U)^(5*2^R)) := by gcongr
      _ = _ := by rw [mul_pow,pow_succ]; ring
  unfold X at hx
  unfold constant
  exact_mod_cast hx

private theorem log_compare (hb : 2 ≤ b) {k D h r e : ℕ}
    (hx : b^(2^k) ≤ D * (T h r)^e) :
    2^k ≤ Nat.log 2 D + 1 + (2+4*r+Nat.log 2 h)*e := by
  have hd := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add, pow_mul]
  exact (Nat.pow_le_pow_left hb _).trans
    (hx.trans (Nat.mul_le_mul hd (Nat.pow_le_pow_left (log_T _ _) _)))

/-- A pair of aligned full blocks in an extreme run at scale 2^k bounds
the scale in terms of the remaining r levels and the multiplier h. -/
theorem scale_bound (hb : 2 ≤ b) (ε : ℕ → Bool) (R : ℕ)
    (hR : ∀ n : ℕ, ∃ l, n ≤ l ∧ l < n+R ∧ ε (l+1) = true)
    (h : ℤ) (hh : h ≠ 0) (k r : ℕ) (hr : 1 ≤ r)
    (hl : LongRun b (2^k) (2^(k+r)) (h*(L b ε (k+r))^2)) :
    2^k ≤ Nat.log 2 (constant b R 14) + 1 + (2+4*r+Nat.log 2 h.natAbs)*(5*2^R+1) := by
  obtain ⟨m,hm,h₁,h₂⟩ := TMNoRun.obstruction_segment hb ε h hh k r hr hl
  obtain ⟨j,hj⟩ := TMExclude.small_implies_close hb ε k m h₂
  have he : (E h.natAbs r : ℝ) ≤ 10*(T h.natAbs r:ℝ) := by
    exact_mod_cast errors h.natAbs r (by omega)
  have hm' : |(m:ℝ)| ≤ (T h.natAbs r:ℝ) := by
    rw [← Int.cast_abs, ← Int.cast_natCast]
    exact Int.cast_le.mpr h₁
  apply log_compare hb
  apply compare hb ε R hR k 14 (T h.natAbs r) m j hm h₁
  refine hj.trans (div_le_div_of_nonneg_right ?_ (by linarith [X_two hb k]))
  change 4 * |(m:ℝ)| + (E h.natAbs r : ℝ) ≤ _
  norm_num
  linarith

/-- Every all-zero or all-(b−1) run within the low 2^k digits obeys this
bound. Digits are taken by Euclidean reduction, so h can have either sign. -/
theorem logarithmic (hb : 2 ≤ b) (ε : ℕ → Bool) (R : ℕ)
    (hR : ∀ n : ℕ, ∃ l, n ≤ l ∧ l < n+R ∧ ε (l+1) = true)
    (h : ℤ) (hh : h ≠ 0) (k j ℓ : ℕ) (hj : j+ℓ ≤ 2^k)
    (hrun : Extreme b j ℓ (h*(L b ε k)^2)) :
    ℓ ≤ 6*(Nat.log 2 (constant b R 14) + 1 + (2+4*k+Nat.log 2 h.natAbs)*(5*2^R+1)) := by
  by_cases small : ℓ < 3
  · omega
  let t := Nat.log 2 (ℓ/3)
  have hlo : 2^t ≤ ℓ/3 := Nat.pow_log_le_self _ (by omega)
  have hhi : ℓ/3 < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hhi
  have htk : t < k := by
    by_contra! h
    have huv := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have h₀ := Nat.two_pow_pos t
    omega
  have hl := extreme_long b (2^t) _ j ℓ _ hb (by omega) hj hrun
  have he : LongRun b (2^t) (2^(t+(k-t))) (h*(L b ε (t+(k-t)))^2) := by
    rw [Nat.add_sub_of_le htk.le]
    exact hl
  have hs := scale_bound hb ε R hR h hh t (k-t) (by omega) he
  calc
    ℓ ≤ 6*2^t := by omega
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      refine hs.trans ?_
      gcongr
      exact Nat.sub_le _ _

end TMLogRun
