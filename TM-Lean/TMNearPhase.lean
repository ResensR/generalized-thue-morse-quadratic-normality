import TMCopies
import TMAligned
noncomputable section
namespace TMNearPhase
open TMCopies TMPhysical TMProduct TMAligned

theorem detect (R : ℕ) (_hr : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, ‖phase x - 1‖ < δ →
      ∃ n : ℤ, R * |x - n| ≤ (1:ℝ) := by
  let u : ℝ := 1 / ((R:ℝ) + 2)
  have hp : 0 < u := by unfold u; positivity
  have hu : u ≤ 1 / 2 := by
    unfold u
    exact one_div_le_one_div_of_le (by norm_num) (by simp)
  have hn : (Set.Icc u (1-u)).Nonempty := ⟨u,le_rfl,by linarith⟩
  have hc : Continuous (fun x : ℝ => ‖phase x-1‖) := by
    unfold phase
    exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id')).mul continuous_const)).sub continuous_const).norm
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  have pos : 0 < ‖phase y - 1‖ := by
    apply norm_pos_iff.mpr
    intro h
    obtain ⟨n,he⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
    have hy' : y = (n:ℝ) := by
      apply Complex.ofReal_injective
      push_cast at he ⊢
      apply mul_right_cancel₀ (show 2*(Real.pi:ℂ)*Complex.I ≠ 0 by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
      exact (by ring : (y:ℂ) * _ = _).trans he
    have h1 : 0 < (n:ℝ) := by linarith [hy.1]
    have h2 : (n:ℝ) < 1 := by linarith [hy.2]
    have h3 : 0 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    omega
  refine ⟨_,pos,?_⟩
  intro x hx
  have ex := Int.fract_add_floor x
  have hfrac : ‖phase (Int.fract x)-1‖ < ‖phase y-1‖ := by
    rwa [← ex,phase_add,phase_int,mul_one] at hx
  have hu' : (R:ℝ)*u ≤ 1 := by
    unfold u
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  by_cases h : Int.fract x < u
  · refine ⟨⌊x⌋,(mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hu'⟩
    rw [show x-↑⌊x⌋=Int.fract x from rfl,abs_of_nonneg (Int.fract_nonneg x)]
    exact h.le
  have h' : 1-u < Int.fract x := by
    by_contra! h'
    exact (not_lt_of_ge (hm (show Int.fract x ∈ Set.Icc u (1-u) from ⟨le_of_not_gt h,h'⟩))) hfrac
  refine ⟨⌊x⌋+1,(mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hu'⟩
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.fract_lt_one x]

theorem modulus_pos {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : 0 < modulus b k := by
  have hx := X_ge hb k
  unfold modulus
  have h := TMConcrete.den_pos (D:=X b k) (by omega)
  omega

theorem detect_small (R : ℕ) (hr : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {b : ℕ}, 2 ≤ b → ∀ (ε : ℕ → Bool) (k i : ℕ) (p q : ℤ),
      ‖phase (theta b ε k i p q)-1‖ < δ →
      small R (modulus b k) (dot (p,q) (point b ε k i)) 1 := by
  obtain ⟨δ,hδ,cap⟩ := detect R hr
  refine ⟨δ,hδ,?_⟩
  intro b hb ε k i p q h
  obtain ⟨n,hn⟩ := cap _ h
  have hm : (0:ℝ) < modulus b k := by exact_mod_cast modulus_pos hb k
  unfold theta at hn
  rw [div_sub' hm.ne', abs_div,abs_of_pos hm,← mul_div_assoc,
    div_le_iff₀ hm] at hn
  refine ⟨n,?_⟩
  rw [Int.toNat_natCast,Int.natAbs_natCast]
  have hh : (R:ℝ)*|((dot (p,q) (point b ε k i) - (modulus b k:ℤ)*n : ℤ):ℝ)| ≤
      1*(modulus b k:ℝ) := by
    simp only [dot]
    push_cast
    simpa [mul_comm (n:ℝ)] using hn
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul, Int.natCast_natAbs]
  exact_mod_cast hh
end TMNearPhase
