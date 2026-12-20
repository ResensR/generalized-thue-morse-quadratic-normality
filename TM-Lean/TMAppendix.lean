import TMIrrational

/-!
# Appendix B. Explicit Diophantine separation for bounded gaps

The first two partial products provide uniform control of the numerator.
This retains the factor |m| and saves two powers of X in the lower bound.
-/

namespace TMAppendix
open TMProduct

variable {b : ℕ}

private theorem nearest (m j A B : ℤ) (t x : ℝ)
    (h : 96 * |(m:ℝ)| ≤ x) (hx0 : 0 < x) (hB : 0 < (B:ℝ))
    (hu : |(B:ℝ)*t-A| ≤ 48/x) :
    |(m:ℝ)| * |(B:ℝ)*t-A| ≤ (B:ℝ) * |(m:ℝ)*t-j| := by
  have hmu : |(m:ℝ)*((B:ℝ)*t-A)| ≤ 1/2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hx0]
    linarith
  let D : ℤ := B*j - m*A
  have eq : (m:ℝ)*((B:ℝ)*t-A) - D = (B:ℝ)*((m:ℝ)*t-j) := by
    dsimp only [D]
    push_cast
    ring
  rw [← abs_mul,show (B:ℝ) * |(m:ℝ)*t-j| = |(B:ℝ)*((m:ℝ)*t-j)| by
    rw [abs_mul,abs_of_pos hB],← eq]
  by_cases hd : D = 0
  · rw [hd, Int.cast_zero, sub_zero]
  · have hd' : 1 ≤ |(D:ℝ)| := by exact_mod_cast Int.one_le_abs hd
    rw [abs_sub_comm]
    exact le_trans (by linarith : |(m:ℝ)*((B:ℝ)*t-A)| ≤
      |(D:ℝ)| - |(m:ℝ)*((B:ℝ)*t-A)|) (abs_sub_abs_le_abs_sub _ _)

/-- The first partial product and its tail already give a uniform lower bound. -/
theorem approx_lower (hb : 2 ≤ b) (ε : ℕ → Bool) {l : ℕ} (hl : 1 ≤ l) :
    1/(2*(b:ℝ)^2) ≤ approx b ε l := by
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hx : (X b 1:ℝ) = (b:ℝ)^2 := by norm_num [X]
  have h₁ : 1/(b:ℝ)^2 ≤ approx b ε 1 := by
    have hL : 1 ≤ (L b ε 1:ℝ) := by
      have := (L_bounds hb ε 1).1
      exact_mod_cast (show 1 ≤ L b ε 1 by omega)
    rw [approx,hx]
    exact div_le_div_of_nonneg_right hL (sq_nonneg _)
  have h₂ : radius b ε 1 ≤ approx b ε 1 / 2 := by
    rw [radius,hx]
    exact div_le_div_of_nonneg_left (approx_pos hb ε 1).le (by norm_num) (by nlinarith)
  rw [show 1/(2*(b:ℝ)^2) = 1/(b:ℝ)^2/2 by ring]
  linarith [(abs_le.mp (finite_tail hb ε hl)).1]

/-- Keeping the multiplier and the uniform lower bound on L/X improves
the scale dependence of the separation to the fifth power. -/
theorem sharp_separation (hb : 2 ≤ b) (ε : ℕ → Bool) (l : ℕ) (hl : 1 ≤ l)
    (he : ε (l+1) = true) (hX : 4096 ≤ X b l)
    (m j : ℤ) (hm : 96 * |m| ≤ X b l) :
    |(m:ℝ)| / (32*(b:ℝ)^4*(X b l:ℝ)^5) ≤ |(m:ℝ) * τ b ε ^ 2 - j| := by
  obtain ⟨w,hw,ht⟩ := factorization hb ε l he
  obtain ⟨hL,hL'⟩ := L_bounds hb ε l
  obtain ⟨A,B,hB,hB',_,h₁,h₂⟩ := TMAnalytic.pade _ _ _ _ _ _ hX hL hL' hw ht
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hx0 : 0 < (X b l:ℝ) := by linarith [X_two hb l]
  have hB₁ : (B:ℝ) ≤ 32*(X b l:ℝ)^4 := by exact_mod_cast hB'
  have hnear := nearest m j A B (τ b ε ^ 2) (X b l) (by exact_mod_cast hm) hx0
    (by exact_mod_cast hB) h₂
  have hr : 1/((b:ℝ)^4*(X b l:ℝ)) ≤ |(B:ℝ)*τ b ε^2-A| := by
    refine le_trans ?_ h₁
    calc
      _ ≤ 8*(1/(2*(b:ℝ)^2))^2/(X b l:ℝ) := by field_simp; norm_num
      _ ≤ _ := by
        have ht' := approx_lower hb ε hl
        unfold approx at ht'
        gcongr
  calc
    _ = (|(m:ℝ)| * (1/((b:ℝ)^4*(X b l:ℝ)))) / (32*(X b l:ℝ)^4) := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < 32*(X b l:ℝ)^4), mul_comm _ (32*_)]
      exact ((mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans hnear).trans
        (mul_le_mul_of_nonneg_right hB₁ (abs_nonneg _))

/-- Appendix B, (14), with K_b = b+4096. The displayed power of |m|
is 1 − 5·2^R. No bound on the target integer j is necessary. -/
theorem bounded_gaps (hb : 2 ≤ b) (ε : ℕ → Bool) (R : ℕ)
    (hR : ∀ n : ℕ, ∃ l, n ≤ l ∧ l < n+R ∧ ε (l+1) = true)
    (m j : ℤ) (hm : m ≠ 0) :
    |(m:ℝ)| / (32*(b:ℝ)^4 * (((b:ℝ)+4096)* |(m:ℝ)|)^(5*2^R)) ≤
      |(m:ℝ) * τ b ε ^ 2 - j| := by
  let Y : ℤ := ((b:ℤ)+4096)* |m|
  have h1 : 1 ≤ |m| := Int.one_le_abs hm
  have hY : (b:ℤ)+4096 ≤ Y := le_mul_of_one_le_right (by omega) h1
  have hY' : 96* |m| ≤ Y := mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
  have ex : ∃ i, Y ≤ X b i := by
    have hx := X_ge hb Y.natAbs
    exact ⟨Y.natAbs, by omega⟩
  let i := Nat.find ex
  have hxi : Y ≤ X b i := Nat.find_spec ex
  have hi : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega] at hxi
    simp [X] at hxi
    omega
  have hprev : X b (i-1) < Y := lt_of_not_ge (Nat.find_min ex (show i-1 < i by omega))
  obtain ⟨l,hl,hl',he⟩ := hR i
  have hmono {a c : ℕ} (h : a ≤ c) : X b a ≤ X b c :=
    pow_le_pow_right₀ (by omega : 1 ≤ (b:ℤ)) (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h)
  have hlow := hxi.trans (hmono hl)
  have hhigh : X b l ≤ Y^(2^R) := by
    refine (hmono (show l ≤ i-1+R by omega)).trans ?_
    rw [X_add]
    exact pow_le_pow_left₀ (by have := X_ge hb (i-1); omega) hprev.le _
  have hhigh' : (X b l : ℝ) ≤ (((b:ℝ)+4096)* |(m:ℝ)|)^(2^R) := by
    dsimp only [Y] at hhigh
    exact_mod_cast hhigh
  have hs := sharp_separation hb ε l (by omega) he (by omega) m j (hY'.trans hlow)
  have hx0 : 0 < (X b l : ℝ) := by linarith [X_two hb l]
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  refine le_trans ?_ hs
  rw [Nat.mul_comm 5, pow_mul]
  gcongr

end TMAppendix

