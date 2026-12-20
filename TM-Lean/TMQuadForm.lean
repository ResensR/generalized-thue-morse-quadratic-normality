import TMNormal

noncomputable section
namespace TMQuadForm
open TMNormal TMProduct TMSeries

theorem clear (a d e : ℚ) (ha : a ≠ 0) :
    ∃ A B C D : ℤ, A ≠ 0 ∧ D ≠ 0 ∧
      ∀ x : ℝ, (D:ℝ)*quad a d e x = A*x^2+B*x+C := by
  refine ⟨a.num*d.den*e.den, d.num*a.den*e.den, e.num*a.den*d.den,
      (a.den:ℤ)*d.den*e.den, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr ha)
      (Int.ofNat_ne_zero.mpr d.den_pos.ne')) (Int.ofNat_ne_zero.mpr e.den_pos.ne')
  · have := a.den_pos
    have := d.den_pos
    have := e.den_pos
    positivity
  · intro x
    have h1 : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
    have h2 : (0:ℝ) < d.den := by exact_mod_cast d.den_pos
    have h3 : (0:ℝ) < e.den := by exact_mod_cast e.den_pos
    unfold quad
    push_cast
    rw [Rat.cast_def a,Rat.cast_def d,Rat.cast_def e]
    field_simp

theorem reduce_all (b : ℕ) (hb : 2 ≤ b)
    (a d e : ℚ) (ha : a ≠ 0) :
    ∃ A B C D : ℤ, A ≠ 0 ∧ D ≠ 0 ∧
      ∀ ε, (D:ℝ)*quad a d e (c b ε) = A*(τ b ε)^2+B*τ b ε+C := by
  let q := 1 / ((b : ℚ)-1)
  let a' := a / 4
  let d' := -(a*q+d)/2
  let e' := a*q^2/4 + d*q/2 + e
  obtain ⟨A,B,C,D,hA,hD,h⟩ := clear a' d' e' (div_ne_zero ha (by norm_num))
  refine ⟨A,B,C,D,hA,hD,?_⟩
  intro ε
  rw [← h,τ_eq_c hb]
  unfold quad a' d' e' q
  push_cast
  ring

theorem reduce (b : ℕ) (hb : 2 ≤ b) (ε : ℕ → Bool)
    (a d e : ℚ) (ha : a ≠ 0) :
    ∃ A B C D : ℤ, A ≠ 0 ∧ D ≠ 0 ∧
      (D:ℝ)*quad a d e (c b ε) = A*(τ b ε)^2+B*τ b ε+C := by
  obtain ⟨A,B,C,D,hA,hD,h⟩ := reduce_all b hb a d e ha
  exact ⟨A,B,C,D,hA,hD,h ε⟩

end TMQuadForm
