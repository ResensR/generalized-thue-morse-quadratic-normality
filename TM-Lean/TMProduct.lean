import TMAlgebra
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real product and uniform tail estimates (§5.1)

Here true means a negative sign. The argument uses shrinking enclosures
of consecutive normalized products, with no restriction on the gaps.
-/
noncomputable section
namespace TMProduct
open Filter Topology

def X (b k : ℕ) : ℤ := (b : ℤ)^(2^k)

def sign (e : Bool) : ℤ := if e then -1 else 1

def L (b : ℕ) (ε : ℕ → Bool) : ℕ → ℤ
  | 0 => 1
  | k+1 => (X b k + sign (ε k)) * L b ε k

def approx (b : ℕ) (ε : ℕ → Bool) (k : ℕ) : ℝ :=
  (L b ε k : ℝ) / (X b k : ℝ)

/-- Defined by its limit. Convergence is proved in tendsto_approx. -/
def τ (b : ℕ) (ε : ℕ → Bool) := limUnder atTop (approx b ε)

variable {b : ℕ}

theorem X_succ (b k : ℕ) : X b (k+1) = X b k ^ 2 := by
  unfold X
  rw [Nat.pow_succ, pow_mul]

theorem X_ge (hb : 2 ≤ b) (k : ℕ) : (k : ℤ) + 2 ≤ X b k := by
  induction k with
  | zero =>
    simpa [X] using (show (2 : ℤ) ≤ b by exact_mod_cast hb)
  | succ k ih =>
    rw [X_succ, Nat.cast_succ]
    have hk : (2 : ℤ) ≤ X b k := by omega
    nlinarith

theorem X_two (hb : 2 ≤ b) (k : ℕ) : 2 ≤ (X b k : ℝ) := by
  have h := X_ge hb k
  exact_mod_cast (show (2 : ℤ) ≤ X b k by omega)

theorem L_strict (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    0 < L b ε k ∧ L b ε k ≤ X b k - 1 := by
  induction k with
  | zero =>
    rw [L]
    have := X_ge hb 0
    omega
  | succ k ih =>
    have h := X_ge hb k
    have hs : -1 ≤ sign (ε k) ∧ sign (ε k) ≤ 1 := by
      cases ε k <;> simp [sign]
    rw [L, X_succ]
    constructor
    · exact mul_pos (by omega) ih.1
    · calc
        _ ≤ (X b k + 1) * (X b k - 1) :=
          mul_le_mul (by omega) ih.2 ih.1.le (by omega)
        _ = _ := by ring

theorem L_bounds (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    0 < L b ε k ∧ L b ε k ≤ X b k := by
  have := L_strict hb ε k
  omega

theorem approx_pos (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) : 0 < approx b ε k := by
  have hl : 0 < (L b ε k : ℝ) := by exact_mod_cast (L_strict hb ε k).1
  exact div_pos hl (by linarith [X_two hb k])

theorem approx_le_one (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) : approx b ε k ≤ 1 := by
  apply (div_le_one (by linarith [X_two hb k] : (0 : ℝ) < X b k)).mpr
  exact_mod_cast (L_bounds hb ε k).2

theorem approx_succ (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    approx b ε (k+1) = approx b ε k *
      (1 + (if ε k then (-1 : ℝ) else 1) * (1 / (X b k : ℝ))) := by
  have hx : (0 : ℝ) < X b k := by linarith [X_two hb k]
  unfold approx
  rw [L, X_succ, Int.cast_mul, Int.cast_add, Int.cast_pow]
  have hs : (sign (ε k) : ℝ) = (if ε k then (-1 : ℝ) else 1) := by
    cases ε k <;> simp [sign]
  rw [hs]
  field_simp

def radius (b : ℕ) (ε : ℕ → Bool) (k : ℕ) : ℝ :=
  approx b ε k / ((X b k : ℝ) - 1)

private theorem step_radius (a x s : ℝ) (ha : 0 < a) (hx : 2 ≤ x) (hs : |s| = 1) :
    |a * (1 + s * (1/x)) - a| + a * (1 + s * (1/x)) / (x^2-1) ≤ a / (x-1) := by
  have px : 0 < x := by linarith
  have p₁ : 0 < x - 1 := by linarith
  have p₂ : 0 < x^2 - 1 := by nlinarith
  have diff : |a * (1 + s * (1/x)) - a| = a / x := by
    rw [show a * (1 + s * (1/x)) - a = s * (a/x) by ring, abs_mul, hs,
      abs_of_pos (div_pos ha px), one_mul]
  rw [diff]
  calc
    _ ≤ a/x + a * (1 + 1 * (1/x)) / (x^2-1) := by
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ p₂.le
      apply mul_le_mul_of_nonneg_left _ ha.le
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq hs) (by positivity)
    _ = _ := by field_simp; ring

theorem radius_step (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    |approx b ε (k+1) - approx b ε k| + radius b ε (k+1) ≤ radius b ε k := by
  unfold radius
  rw [X_succ, Int.cast_pow, approx_succ hb]
  exact step_radius _ _ _ (approx_pos hb ε k) (X_two hb k) (by cases ε k <;> simp)

theorem finite_tail (hb : 2 ≤ b) (ε : ℕ → Bool) {k n : ℕ} (h : k ≤ n) :
    |approx b ε n - approx b ε k| ≤ radius b ε k := by
  have aux : |approx b ε n - approx b ε k| + radius b ε n ≤ radius b ε k := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      linarith only [ih, radius_step hb ε n,
        abs_sub_le (approx b ε (n+1)) (approx b ε n) (approx b ε k)]
  have hpos : 0 ≤ radius b ε n := div_nonneg (approx_pos hb ε n).le
    (by linarith [X_two hb n])
  exact (le_add_of_nonneg_right hpos).trans aux

theorem radius_le (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    radius b ε k ≤ 1 / ((k : ℝ) + 1) := by
  apply div_le_div₀ (by norm_num) (approx_le_one hb ε k) (by positivity)
  have : (k : ℝ) + 2 ≤ X b k := by exact_mod_cast X_ge hb k
  linarith

/-- The normalized integers converge for every choice of signs. -/
theorem tendsto_approx (hb : 2 ≤ b) (ε : ℕ → Bool) :
    Tendsto (approx b ε) atTop (𝓝 (τ b ε)) := by
  have c : CauchySeq (approx b ε) := by
    refine cauchySeq_of_le_tendsto_0' (fun n => 1 / ((n : ℝ) + 1)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro n m h
    rw [Real.dist_eq, abs_sub_comm]
    exact (finite_tail hb ε h).trans (radius_le hb ε n)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  unfold τ
  rwa [hx.limUnder_eq]

/-- The interval has a relative radius exactly 1/(X − 1). -/
theorem tail_bound (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    |τ b ε - approx b ε k| ≤ approx b ε k / ((X b k : ℝ) - 1) := by
  apply le_of_tendsto ((tendsto_approx hb ε).sub
    (tendsto_const_nhds (x := approx b ε k))).abs
  filter_upwards [eventually_ge_atTop k] with n hn
  exact finite_tail hb ε hn

theorem relative_bound (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    |τ b ε / approx b ε k - 1| ≤ 1 / ((X b k : ℝ) - 1) := by
  have ha := approx_pos hb ε k
  rw [div_sub_one ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha]
  convert tail_bound hb ε k using 1
  ring

theorem τ_bounds (hb : 2 ≤ b) (ε : ℕ → Bool) : 0 < τ b ε ∧ τ b ε ≤ 1 := by
  refine ⟨?_, le_of_tendsto' (tendsto_approx hb ε) (approx_le_one hb ε)⟩
  have hr := abs_le.mp (tail_bound hb ε 1)
  have h : (1 : ℝ) < (X b 1 : ℝ) - 1 := by
    have hg : (1 : ℝ) + 2 ≤ (X b 1 : ℝ) := by exact_mod_cast X_ge hb 1
    linarith
  have ht := div_lt_self (approx_pos hb ε 1) h
  linarith

private theorem sq_relative {r y : ℝ} (hy : 2 ≤ y)
    (h : |r - 1| ≤ 1 / (y-1)) : |(r^2 - 1)*y| ≤ 8 := by
  have hp : 0 < y-1 := by linarith
  have h₁ : |r - 1| ≤ 1 := h.trans ((div_le_one hp).mpr (by linarith))
  have h₂ : |r + 1| ≤ 3 := by
    obtain ⟨hl,hr⟩ := abs_le.mp h₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |r - 1| * y ≤ 2 := by linarith [(le_div_iff₀ hp).mp h]
  rw [show (r^2-1)*y = ((r-1)*y)*(r+1) by ring, abs_mul, abs_mul,
    abs_of_pos (by linarith : 0 < y)]
  exact (mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The multiplicative correction to the square at any depth. -/
theorem square_tail (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    ∃ w : ℝ, |w| ≤ 8 ∧
      τ b ε ^ 2 = approx b ε k ^ 2 * (1 + (1 / (X b k : ℝ))*w) := by
  let r := τ b ε / approx b ε k
  refine ⟨(r^2 - 1)*(X b k : ℝ), sq_relative (X_two hb k) (relative_bound hb ε k), ?_⟩
  have ha := approx_pos hb ε k
  have hx : 0 < (X b k : ℝ) := by linarith [X_two hb k]
  unfold r
  field_simp
  ring

theorem X_add (b k j : ℕ) : X b (k+j) = X b k ^ (2^j) := by
  unfold X
  rw [Nat.pow_add, pow_mul]

private theorem inv_X_add (b k j : ℕ) :
    1 / (X b (k+j) : ℝ) = (1 / (X b k : ℝ)) ^ (2^j) := by
  rw [X_add, Int.cast_pow, div_pow, one_pow]

/-- Isolate the three factors needed for the Padé identity. -/
theorem factorization (hb : 2 ≤ b) (ε : ℕ → Bool) (l : ℕ)
    (hn : ε (l+1) = true) :
    ∃ w : ℝ, |w| ≤ 8 ∧
      τ b ε ^ 2 = ((L b ε l : ℝ)/(X b l : ℝ))^2 *
        TMAlgebra.head (if ε l then (-1 : ℝ) else 1)
          (if ε (l+2) then (-1 : ℝ) else 1) (1 / (X b l : ℝ)) *
        (1 + (1 / (X b l : ℝ))^8*w) := by
  obtain ⟨w, hw, ht⟩ := square_tail hb ε (l+3)
  refine ⟨w, hw, ht.trans ?_⟩
  rw [approx_succ hb ε (l+2), approx_succ hb ε (l+1), approx_succ hb ε l,
    inv_X_add b l 3, inv_X_add b l 2, inv_X_add b l 1, hn]
  simp only [ite_true, neg_one_mul, ← sub_eq_add_neg,
    show 2^1 = (2 : ℕ) by decide, show 2^2 = (4 : ℕ) by decide,
    show 2^3 = (8 : ℕ) by decide, approx, TMAlgebra.head, mul_pow, mul_assoc]

end TMProduct
