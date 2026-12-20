import TMNormal
import TMIrrational

/-!
# Finite complementation

After the last complement, L / (X - 1) remains constant. Its real limit
is rational. For a rational number of denominator d a word of value one
cannot occur at any length l such that 2*d < b^l.
-/

namespace TMFiniteRule
open TMProduct TMNormal Filter Topology

variable {b : ℕ}

/-- An exact expression for the signed series when the tail is all copies. -/
theorem period (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) (hk : ∀ n ≥ k, ε n = false) :
    τ b ε = (L b ε k : ℝ) / ((X b k : ℝ)-1) := by
  let q := (L b ε k : ℝ) / ((X b k : ℝ)-1)
  have exactL (n : ℕ) (hn : k ≤ n) : (L b ε n : ℝ) = q * ((X b n : ℝ)-1) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have hne : (X b k : ℝ)-1 ≠ 0 := by linarith [X_two hb k]
      exact (div_mul_cancel₀ _ hne).symm
    | succ n hn ih =>
      rw [L, X_succ, hk n hn]
      simp only [sign, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_add,
        Int.cast_one, Int.cast_pow, ih]
      ring
  have hx : Tendsto (fun n : ℕ => (X b n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    exact_mod_cast (show (n : ℤ) ≤ X b n by linarith [X_ge hb n])
  have he : (fun n : ℕ => q - q * ((X b n : ℝ))⁻¹) =ᶠ[atTop] approx b ε := by
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [approx,exactL n hn]
    have hx0 : 0 < (X b n : ℝ) := by linarith [X_two hb n]
    field_simp
  have ht : Tendsto (approx b ε) atTop (𝓝 (q - q * 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hx))).congr' he
  simpa [q] using tendsto_nhds_unique (tendsto_approx hb ε) ht

theorem rational (hb : 2 ≤ b) (ε : ℕ → Bool) (hf : ¬ TMIrrational.Infinite ε) :
    ∃ q : ℚ, TMSeries.c b ε = q := by
  unfold TMIrrational.Infinite at hf
  push Not at hf
  obtain ⟨k,hk⟩ := hf
  have h := period hb ε k (fun n hn => Bool.eq_false_iff.mpr (hk n hn))
  rw [TMSeries.τ_eq_c hb] at h
  refine ⟨(1 / ((b : ℚ)-1) - (L b ε k : ℚ) / ((X b k : ℚ)-1))/2, ?_⟩
  push_cast
  linarith

theorem missing_word (b : ℕ) (q : ℚ) (l : ℕ) (hl : 2*q.den < b^l) (j : ℕ) :
    block b q j l ≠ 1 := by
  let x := (b:ℝ)^j * (q:ℝ)
  let m := (b:ℤ)^j * q.num - ⌊x⌋ * (q.den:ℤ)
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have hm : (m:ℝ) = Int.fract x * (q.den:ℝ) := by
    unfold m
    push_cast
    rw [Int.fract]
    conv_rhs => lhs; lhs; unfold x; rw [Rat.cast_def]
    field_simp
  have hs : (2:ℝ)*q.den < (b:ℝ)^l := by exact_mod_cast hl
  intro h
  change ⌊(b:ℝ)^l * Int.fract x⌋₊ = 1 at h
  have hlo : (1:ℝ) ≤ (b:ℝ)^l * Int.fract x := by
    simpa [h] using Nat.floor_le (show 0 ≤ (b:ℝ)^l * Int.fract x from
      mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hhi : (b:ℝ)^l * Int.fract x < 2 := by
    simpa [h,one_add_one_eq_two] using Nat.lt_floor_add_one ((b:ℝ)^l * Int.fract x)
  have hlt : (0:ℝ) < Int.fract x := by
    by_contra! h'
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (b:ℝ)^l by positivity) h')) (lt_of_lt_of_le zero_lt_one hlo)
  have hp : (0:ℝ) < m := hm.symm ▸ mul_pos hlt hd
  have hp' : 1 ≤ m := by exact Int.add_one_le_of_lt (by exact_mod_cast hp : 0 < m)
  have h1 : (1:ℝ) ≤ Int.fract x * q.den := by rw [← hm]; exact_mod_cast hp'
  nlinarith [mul_lt_mul_of_pos_right hs hlt]

theorem not_normal (hb : 2 ≤ b) (q : ℚ) : ¬ Normal b q := by
  intro h
  let l := 2*q.den
  have hl : 2*q.den < b^l := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  have ht := h l 1 (by have := q.den_pos; omega)
  have hz : freq b q l 1 = fun _ => 0 := by
    funext N
    simp [freq,hit,missing_word b q l hl]
  rw [hz] at ht
  have eq := tendsto_nhds_unique ht tendsto_const_nhds
  have : 0 < b := by omega
  exact (by positivity : (0:ℝ) < 1 / (b:ℝ)^l).ne' eq

theorem finite (hb : 2 ≤ b) (ε : ℕ → Bool) (hf : ¬ TMIrrational.Infinite ε)
    (a d e : ℚ) : ¬ Normal b (quad a d e (TMSeries.c b ε)) := by
  obtain ⟨q,hq⟩ := rational hb ε hf
  rw [hq]
  have hv : quad a d e q = ((a*q^2+d*q+e:ℚ):ℝ) := by
    unfold quad
    push_cast
    rfl
  rw [hv]
  exact not_normal hb _

end TMFiniteRule
