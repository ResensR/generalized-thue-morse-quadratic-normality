import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite averaging and squared energy contraction

Delete the entries smaller in norm than the threshold. The deleted norm is at
most ε in each row, so the squared mean norm changes by at most 2ε. On good
rows Cauchy-Schwarz recovers the fraction of surviving entries. Exceptional
rows cost their total density.
-/
noncomputable section
namespace TMJensen
open Finset
open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem triangle (z : X → ℂ) : ‖𝔼 i, z i‖ ≤ 𝔼 i, ‖z i‖ := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem jensen [Nonempty X] (z : X → ℂ) : ‖𝔼 i, z i‖^2 ≤ 𝔼 i, ‖z i‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (triangle z) 2)
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) (fun i => ‖z i‖)

theorem truncate [Nonempty Y] (z : Y → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (hf : ∀ i, ‖z i‖ ≤ 1) :
    ‖𝔼 i, z i‖^2 ≤ (𝔼 i, if ε ≤ ‖z i‖ then (1:ℝ) else 0) * (𝔼 i, ‖z i‖^2) + 2*ε := by
  let w := fun i => if ε ≤ ‖z i‖ then (1:ℝ) else 0
  let u := 𝔼 i, ‖z i‖
  let v := 𝔼 i, w i * ‖z i‖
  have hu : u ≤ 1 := expect_le univ_nonempty (fun i _ => hf i)
  have huv : 0 ≤ u-v := by
    apply sub_nonneg.mpr
    apply expect_le_expect
    intro i _
    unfold w
    split
    · simp
    · simp
  have hv : u-v ≤ ε := by
    unfold u v
    rw [← expect_sub_distrib]
    apply expect_le univ_nonempty
    intro i _
    unfold w
    split
    · simpa using he
    · rename_i hi
      simpa using (not_le.mp hi).le
  have hsq : u^2 ≤ v^2 + 2*ε := by
    have h := mul_le_mul_of_nonneg_left (by linarith : u+v ≤ 2) huv
    nlinarith
  have hc : v^2 ≤ (𝔼 i, w i) * (𝔼 i, ‖z i‖^2) := by
    have hw (i : Y) : w i ^ 2 = w i := by unfold w; split <;> norm_num
    simpa only [hw] using expect_mul_sq_le_sq_mul_sq univ w (fun i => ‖z i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) (triangle z) 2).trans (hsq.trans (add_le_add_left hc _))

theorem decrease_sharp [Nonempty X] [Nonempty Y]
    (F : X → Y → ℂ) (D : X → Prop) [DecidablePred D] {ε : ℝ}
    (he : 0 ≤ ε) (hf : ∀ x y, ‖F x y‖ ≤ 1)
    (hgood : ∀ x, ¬D x → 4*(𝔼 y, if ε ≤ ‖F x y‖ then (1:ℝ) else 0) ≤ 3)
    (hbad : (𝔼 x, if D x then (1:ℝ) else 0) ≤ ε) :
    (𝔼 x, ‖𝔼 y, F x y‖^2) ≤ (3/4) * (𝔼 x, 𝔼 y, ‖F x y‖^2) + 3*ε := by
  have aux (x : X) : ‖𝔼 y, F x y‖^2 ≤
      (3/4)*(𝔼 y, ‖F x y‖^2) + 2*ε + (if D x then 1 else 0) := by
    have hnn : 0 ≤ 𝔼 y, ‖F x y‖^2 := expect_nonneg (fun i _ => sq_nonneg _)
    split
    · have h : ‖𝔼 y, F x y‖ ≤ 1 :=
        (triangle _).trans (expect_le univ_nonempty fun i _ => hf x i)
      have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
      linarith
    · rename_i hx
      rw [add_zero]
      apply le_trans (truncate _ he (hf x))
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_right _ hnn
      linarith [hgood x hx]
  apply le_trans (expect_le_expect (fun x _ => aux x))
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,expect_const univ_nonempty]
  linarith

theorem decrease [Nonempty X] [Nonempty Y]
    (F : X → Y → ℂ) (D : X → Prop) [DecidablePred D] {ε : ℝ}
    (he : 0 < ε) (_he' : ε ≤ 1) (hf : ∀ x y, ‖F x y‖ ≤ 1)
    (hgood : ∀ x, ¬D x → 4*(𝔼 y, if ε ≤ ‖F x y‖ then (1:ℝ) else 0) ≤ 3)
    (hbad : (𝔼 x, if D x then (1:ℝ) else 0) ≤ ε) :
    (𝔼 x, ‖𝔼 y, F x y‖^2) ≤ (3/4) * (𝔼 x, 𝔼 y, ‖F x y‖^2) + 5*ε := by
  apply le_trans (decrease_sharp F D he.le hf hgood hbad)
  apply add_le_add_right
  linarith

end TMJensen
