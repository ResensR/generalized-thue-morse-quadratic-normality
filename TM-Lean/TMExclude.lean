import TMIrrational
import TMAligned

/-!
# Excluding small periodic-square residues (§5.1)

The fixed compact family gives a common separation of every bounded
nonzero multiple of τ² from every integer. The real periodic square has
the same integer numerator and denominator as TMAligned.small. Its
distance from τ² is at most 4/X, uniformly over all signs and bases.
-/

noncomputable section
namespace TMExclude
open TMProduct

variable {b : ℕ}

def periodic (b : ℕ) (ε : ℕ → Bool) (k : ℕ) : ℝ :=
  (L b ε k : ℝ) / ((X b k : ℝ) - 1)

private theorem scaled_radius (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    approx b ε k / ((X b k : ℝ) - 1) ≤ 1 / (X b k : ℝ) := by
  have hx := X_two hb k
  have hx₀ : (0 : ℝ) < X b k := by linarith
  have hx₁ : (0 : ℝ) < X b k - 1 := by linarith
  have hl : (L b ε k : ℝ) ≤ (X b k : ℝ) - 1 := by exact_mod_cast (L_strict hb ε k).2
  unfold approx
  field_simp
  linarith

theorem periodic_error (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    |periodic b ε k ^ 2 - τ b ε ^ 2| ≤ 4 / (X b k : ℝ) := by
  have hx := X_two hb k
  have hx₀ : (0 : ℝ) < X b k := by linarith
  have hx₁ : (0 : ℝ) < X b k - 1 := by linarith
  have hl : (L b ε k : ℝ) ≤ (X b k : ℝ) - 1 := by exact_mod_cast (L_strict hb ε k).2
  have hl₀ : 0 < (L b ε k : ℝ) := by exact_mod_cast (L_strict hb ε k).1
  have hu : 0 < periodic b ε k := div_pos hl₀ hx₁
  have hu' : periodic b ε k ≤ 1 := (div_le_one hx₁).mpr hl
  obtain ⟨ht,ht'⟩ := τ_bounds hb ε
  have ha : |periodic b ε k - approx b ε k| ≤ 1 / (X b k : ℝ) := by
    have heq : periodic b ε k - approx b ε k =
        approx b ε k / ((X b k : ℝ) - 1) := by
      unfold periodic approx
      field_simp
      ring
    rw [heq, abs_of_pos (div_pos (approx_pos hb ε k) hx₁)]
    exact scaled_radius hb ε k
  have diff : |periodic b ε k - τ b ε| ≤ 2 / (X b k : ℝ) := by
    have bound := abs_sub_le (periodic b ε k) (approx b ε k) (τ b ε)
    rw [abs_sub_comm (approx b ε k)] at bound
    have htau := (tail_bound hb ε k).trans (scaled_radius hb ε k)
    exact bound.trans ((add_le_add ha htau).trans_eq (by ring))
  have hsum : |periodic b ε k + τ b ε| ≤ 2 := by
    rw [abs_of_pos (add_pos hu ht)]
    linarith
  rw [sq_sub_sq, abs_mul]
  calc
    _ ≤ 2 * (2 / (X b k : ℝ)) :=
      mul_le_mul hsum diff (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Convert the cleared integer witness to ordinary real distance. -/
theorem small_real {D d z : ℤ} {B : ℕ} (hD : 0 < D) (hd : 0 < d)
    (h : TMAligned.small D d z B) :
    ∃ j : ℤ, |(z : ℝ) / d - j| ≤ (B : ℝ) / D := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j, ?_⟩
  have hi : (D.toNat : ℤ) * ((z - d*j).natAbs : ℤ) ≤ (B : ℤ) * (d.natAbs : ℤ) :=
    by exact_mod_cast hj
  rw [Int.toNat_of_nonneg hD.le, Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_pos hd] at hi
  have hr : (D : ℝ) * |(z : ℝ) - d*j| ≤ (B : ℝ) * d := by exact_mod_cast hi
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [show (z : ℝ) / d - j = ((z : ℝ) - d*j) / d by field_simp,
      abs_div, abs_of_pos hd', div_le_div_iff₀ hd' hD', mul_comm _ (D : ℝ)]
  exact hr

theorem small_implies_close (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) (m : ℤ)
    {B : ℕ} (h : TMAligned.small (X b k) (TMLiftStep.den (X b k))
      (m * L b ε k ^ 2) B) :
    ∃ j : ℤ, |(m : ℝ) * τ b ε ^ 2 - j| ≤ (4 * |(m : ℝ)| + B) / (X b k : ℝ) := by
  have hx := X_ge hb k
  have hd : 0 < TMLiftStep.den (X b k) := by
    unfold TMLiftStep.den
    exact pow_pos (by omega) _
  obtain ⟨j,hj⟩ := small_real (by omega : 0 < X b k) hd h
  unfold TMLiftStep.den at hj
  push_cast at hj
  rw [mul_div_assoc, ← div_pow] at hj
  refine ⟨j, (abs_sub_le _ ((m : ℝ) * periodic b ε k ^ 2) _).trans ?_⟩
  rw [← mul_sub, abs_mul, abs_sub_comm]
  have he := mul_le_mul_of_nonneg_left (periodic_error hb ε k) (abs_nonneg (m : ℝ))
  exact (add_le_add he hj).trans_eq (by ring)

/-- All sufficiently deep prefixes of every mask in K simultaneously
exclude every nonzero multiplier bounded by C. -/
theorem exclude (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (B C : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ ε ∈ K, ∀ m : ℤ, m ≠ 0 → |m| ≤ (C : ℤ) →
      ¬ TMAligned.small (X b k) (TMLiftStep.den (X b k)) (m * L b ε k ^ 2) B := by
  obtain ⟨δ,hδ,sep⟩ := TMIrrational.uniform hb K hc hK C
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt ((4 * (C : ℝ) + B) / δ)
  refine ⟨k₀, ?_⟩
  intro k hk ε hε m hm hC hs
  obtain ⟨j,hj⟩ := small_implies_close hb ε k m hs
  have h := (sep ε hε m j hm hC).trans hj
  have hX : 0 < (X b k : ℝ) := by linarith [X_two hb k]
  have hk' : (k₀ : ℝ) ≤ (X b k : ℝ) := by
    have hx := X_ge hb k
    exact_mod_cast (show (k₀ : ℤ) ≤ X b k by omega)
  have hm' : |(m : ℝ)| ≤ (C : ℝ) := by exact_mod_cast hC
  linarith [(div_lt_iff₀ hδ).mp (hk₀.trans_le hk'), (le_div_iff₀ hX).mp h]

end TMExclude
