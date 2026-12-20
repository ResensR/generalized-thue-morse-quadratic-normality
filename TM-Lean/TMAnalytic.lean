import TMAlgebra
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Explicit two-sided Padé estimate (§5.1)

The only tail input is a bound on w. The two exact identities come from
TMAlgebra. All constants below are absolute, with no limiting argument.
-/
namespace TMAnalytic
open TMAlgebra
noncomputable section

private theorem plus {x y a b : ℝ} (h : |x| ≤ a) (g : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le x y).trans (add_le_add h g)

private theorem minus {x y a b : ℝ} (h : |x| ≤ a) (g : |y| ≤ b) :
    |x-y| ≤ a+b := (abs_sub x y).trans (add_le_add h g)

private theorem times {x y a b : ℝ} (h : |x| ≤ a) (g : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

private theorem sqBd {x a : ℝ} (h : |x| ≤ a) : |x^2| ≤ a^2 := by
  rw [sq, sq]
  exact times h h

private theorem num (n : ℕ) : |(n:ℝ)| ≤ n := le_of_eq (abs_of_nonneg (by positivity))

private theorem head_bound {u v z : ℝ} (hu : |u| = 1) (hv : |v| = 1) (hz : |z| ≤ 1) :
    |head u v z| ≤ 64 := by
  have hp (n : ℕ) : |z^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
  have h1 : |(1:ℝ)| ≤ 1 := by norm_num
  exact le_trans (times (times (sqBd (plus h1 (times hu.le hz))) (sqBd (minus h1 (hp 2))))
    (sqBd (plus h1 (times hv.le (hp 4))))) (by norm_num)

private theorem q_bound {a b u z : ℝ} (ha : |a| ≤ 10) (hb : |b| ≤ 17)
    (hu : |u| = 1) (hz : |z| ≤ 1/4096) :
    0 < 9 - a*u*z + b*z^2 ∧ |9 - a*u*z + b*z^2| ≤ 32 := by
  have h : |a*u*z - b*z^2| ≤ 1 :=
    le_trans (minus (times (times ha hu.le) hz) (times hb (sqBd hz))) (by norm_num)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem leading {c z R : ℝ} (hc : 16 ≤ |c|) (hc' : |c| ≤ 40)
    (hz : |z| ≤ 1/4096) (hr : |R| ≤ 32768) :
    8 ≤ |c+z*R| ∧ |c+z*R| ≤ 48 := by
  have ht : |z*R| ≤ 8 := le_trans (times hz hr) (by norm_num)
  have hg : |c| - |z*R| ≤ |c + z*R| := by
    simpa using abs_sub_abs_le_abs_sub c (-(z*R))
  exact ⟨by linarith,le_trans (plus hc' ht) (by norm_num)⟩

-- Apply the triangle inequality along the coefficient list in the
-- same order as the exact residual identity.
local infixl:65 " +ᵇ " => plus
local infixl:65 " -ᵇ " => minus
local infixl:70 " *ᵇ " => times

private theorem residual_minus {u z w : ℝ} (hu : |u| = 1) (hu2 : u^2 = 1)
    (hz : |z| ≤ 1/4096) (hw : |w| ≤ 8) :
    ∃ C : ℝ, (9-10*u*z+13*z^2) * (head u (-1) z * (1+z^8*w)) - (9+8*u*z-16*z^2) =
      z^5*C ∧ 8 ≤ |C| ∧ |C| ≤ 48 := by
  have hz1 : |z| ≤ 1 := hz.trans (by norm_num)
  have hp (n : ℕ) : |z^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz1
  have hq := (q_bound (a:=(10:ℝ)) (b:=(13:ℝ)) (by norm_num) (by norm_num) hu hz).2
  have hf := head_bound (v:=(-1)) hu (by norm_num) hz1
  have tail := times (times (times (hp 2) hw) hq) hf
  have hr := num 8
     +ᵇ num 16 *ᵇ hu.le *ᵇ hz1 -ᵇ num 14 *ᵇ hp 2
     +ᵇ num 56 *ᵇ hu.le *ᵇ hp 3 +ᵇ num 32 *ᵇ hp 4
     -ᵇ num 32 *ᵇ hu.le *ᵇ hp 5 -ᵇ num 8 *ᵇ hp 6
     -ᵇ num 24 *ᵇ hu.le *ᵇ hp 7 -ᵇ num 24 *ᵇ hp 8
     +ᵇ num 16 *ᵇ hu.le *ᵇ hp 9 +ᵇ num 13 *ᵇ hp 10 +ᵇ tail
  rw [pade_minus u z w hu2]
  refine ⟨-40*u + z*_, ?_, leading (by rw [abs_mul,hu]; norm_num)
    (by rw [abs_mul,hu]; norm_num) hz (hr.trans (by norm_num))⟩
  ring

private theorem residual_plus {u z w : ℝ} (hu : |u| = 1) (hu2 : u^2 = 1)
    (hz : |z| ≤ 1/4096) (hw : |w| ≤ 8) :
    ∃ C : ℝ, (9-2*u*z+17*z^2) * (head u 1 z * (1+z^8*w)) - (9+16*u*z+4*z^2) =
      z^5*C ∧ 8 ≤ |C| ∧ |C| ≤ 48 := by
  have hz1 : |z| ≤ 1 := hz.trans (by norm_num)
  have hp (n : ℕ) : |z^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz1
  have hq := (q_bound (a:=(2:ℝ)) (b:=(17:ℝ)) (by norm_num) (by norm_num) hu hz).2
  have hf := head_bound (v:=1) hu (by norm_num) hz1
  have tail := times (times (times (hp 2) hw) hq) hf
  have hr := (show |(-4:ℝ)| ≤ 4 by norm_num)
     +ᵇ num 32 *ᵇ hu.le *ᵇ hz1 -ᵇ num 10 *ᵇ hp 2
     -ᵇ num 80 *ᵇ hu.le *ᵇ hp 3 -ᵇ num 20 *ᵇ hp 4
     +ᵇ num 64 *ᵇ hu.le *ᵇ hp 5 +ᵇ num 16 *ᵇ hp 6
     -ᵇ num 48 *ᵇ hu.le *ᵇ hp 7 -ᵇ num 12 *ᵇ hp 8
     +ᵇ num 32 *ᵇ hu.le *ᵇ hp 9 +ᵇ num 17 *ᵇ hp 10 +ᵇ tail
  rw [pade_plus u z w hu2]
  refine ⟨-16*u + z*_, ?_, leading (by rw [abs_mul,hu]; norm_num)
    (by rw [abs_mul,hu]; norm_num) hz (hr.trans (by norm_num))⟩
  ring


private theorem scale (X L A B : ℤ) (τ F Q P : ℝ) (hX : 0 < X)
    (hL : 0 < L) (hLX : L ≤ X) (hτ : τ^2 = ((L:ℝ)/X)^2 * F)
    (hQ : 0 < Q ∧ |Q| ≤ 32)
    (hA : (A:ℝ) = (L:ℝ)^2 * (X:ℝ)^2 * P) (hB : (B:ℝ) = (X:ℝ)^4 * Q)
    (hres : ∃ C : ℝ, Q*F-P = ((X:ℝ)⁻¹)^5*C ∧ 8 ≤ |C| ∧ |C| ≤ 48) :
    0 < B ∧ B ≤ 32*X^4 ∧ 0 < |(B:ℝ)*τ^2-A| ∧
    8*((L:ℝ)/X)^2/X ≤ |(B:ℝ)*τ^2-A| ∧ |(B:ℝ)*τ^2-A| ≤ 48/(X:ℝ) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hr : ((L:ℝ)/X)^2 ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    exact (div_le_one hx).mpr (by exact_mod_cast hLX)
  obtain ⟨C,hc,hc₁,hc₂⟩ := hres
  have he : |(B:ℝ)*τ^2-A| = |C| *((L:ℝ)/X)^2/X := by
    have h : (B:ℝ)*τ^2-A = C*((L:ℝ)/X)^2/X := by
      rw [hB,hA,hτ]
      calc
        _ = (L:ℝ)^2*(X:ℝ)^2*(Q*F-P) := by field_simp
        _ = _ := by rw [hc]; field_simp
    rw [h,abs_div,abs_mul,abs_pow,abs_of_pos (div_pos hl hx),abs_of_pos hx]
  have h₁ : 0 < (B:ℝ) := by rw [hB]; exact mul_pos (by positivity) hQ.1
  have h₂ : (B:ℝ) ≤ 32*(X:ℝ)^4 := by
    rw [hB,mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hQ.2) (by positivity)
  have hc₀ : 0 < |C| := lt_of_lt_of_le (by norm_num) hc₁
  rw [he]
  refine ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by positivity,?_,?_⟩
  · gcongr
  · exact div_le_div_of_nonneg_right
      ((mul_le_mul hc₂ hr (sq_nonneg _) (by norm_num)).trans (by norm_num)) hx.le

/-- Explicit two-sided residual. True denotes a minus sign. -/
theorem pade_inv (X L : ℤ) (u v : Bool) (τ w : ℝ)
    (hX : 4096 ≤ X) (hL : 0 < L) (hLX : L ≤ X) (hw : |w| ≤ 8)
    (hτ : τ^2 = ((L:ℝ)/X)^2 * (head ↑(if u then (-1:ℤ) else 1)
      ↑(if v then (-1:ℤ) else 1) ((X:ℝ)⁻¹) * (1+((X:ℝ)⁻¹)^8*w))) :
    ∃ A B : ℤ, 0 < B ∧ B ≤ 32*X^4 ∧ 0 < |(B:ℝ)*τ^2-A| ∧
      8*((L:ℝ)/X)^2/X ≤ |(B:ℝ)*τ^2-A| ∧ |(B:ℝ)*τ^2-A| ≤ 48/(X:ℝ) := by
  let U : ℤ := if u then -1 else 1
  have hu : |(U:ℝ)| = 1 := by cases u <;> norm_num [U]
  have hu2 : (U:ℝ)^2 = 1 := by rw [← sq_abs,hu,one_pow]
  have hx0 : 0 < X := by omega
  have hx : 0 < (X:ℝ) := by exact_mod_cast hx0
  have hz : |(X:ℝ)⁻¹| ≤ 1/4096 := by
    rw [abs_of_pos (inv_pos.mpr hx),one_div,inv_le_inv₀ hx (by norm_num)]
    exact_mod_cast hX
  cases v with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Int.cast_one] at hτ
    refine ⟨L^2*(9*X^2 + 16*U*X + 4), X^2*(9*X^2 - 2*U*X + 17),
      scale X L _ _ τ _ _ _ hx0 hL hLX hτ
        (q_bound (a:=2) (b:=17) (by norm_num) (by norm_num) hu hz)
        ?_ ?_ (residual_plus hu hu2 hz hw)⟩
    all_goals push_cast; field_simp
  | true =>
    simp only [ite_true,Int.cast_neg,Int.cast_one] at hτ
    refine ⟨L^2*(9*X^2 + 8*U*X - 16), X^2*(9*X^2 - 10*U*X + 13),
      scale X L _ _ τ _ _ _ hx0 hL hLX hτ
        (q_bound (a:=10) (b:=13) (by norm_num) (by norm_num) hu hz)
        ?_ ?_ (residual_minus hu hu2 hz hw)⟩
    all_goals push_cast; field_simp

/-- The same estimate with ordinary fractions and signs valued in ℝ. -/
theorem pade (X L : ℤ) (u v : Bool) (τ w : ℝ)
    (hX : 4096 ≤ X) (hL : 0 < L) (hLX : L ≤ X) (hw : |w| ≤ 8)
    (hτ : τ^2 = ((L:ℝ)/X)^2 * head (if u then (-1:ℝ) else 1)
      (if v then (-1:ℝ) else 1) (1/(X:ℝ)) * (1+(1/(X:ℝ))^8*w)) :
    ∃ A B : ℤ, 0 < B ∧ B ≤ 32*X^4 ∧ 0 < |(B:ℝ)*τ^2-A| ∧
      8*((L:ℝ)/X)^2/X ≤ |(B:ℝ)*τ^2-A| ∧ |(B:ℝ)*τ^2-A| ≤ 48/(X:ℝ) := by
  apply pade_inv X L u v τ w hX hL hLX hw
  simpa only [apply_ite Int.cast, Int.cast_neg, Int.cast_one, mul_assoc, one_div] using hτ

end
end TMAnalytic
