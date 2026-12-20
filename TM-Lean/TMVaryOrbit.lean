import TMFourierOrbit

/-!
# Uniform Fourier recurrence and real readout along varying scales

Each bound holds at an individual scale and has no dependence on the mask.
-/
noncomputable section
namespace TMVaryOrbit
open TMProduct Filter Topology Finset TMGeometry TMLiftStep TMFourierOrbit
open TMRealReadout (periodic orbit)

variable {b : ℕ}

theorem step_bound (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) (p : Point) :
    ‖value b ε (k+1) p - (value b ε k (rowStep (ε k) false p) +
      value b ε k (rowStep (ε k) true p)) / 2‖ ≤
    4*Real.pi*(8*(TMContraction.norm p:ℝ))/((2^k:ℕ):ℝ) := by
  let C := 4*Real.pi*(8*(TMContraction.norm p:ℝ))
  have ha := branch_bound hb ε k p false
  have hc := branch_bound hb ε k p true
  simp only [nextR, Bool.false_eq_true, ↓reduceIte, mul_one, Int.cast_one, one_mul,
    show (X b k:ℝ) = (b:ℝ)^(2^k) by simp [X]] at ha hc
  rw [value_eq,value_eq,value_eq,Nat.pow_succ,TMFourierOrbit.split,Nat.cast_mul,Nat.cast_ofNat]
  have eq (u v w y z : ℂ) :
      (u+v)/(z*2) - (w/z + y/z)/2 = ((u-w)+(v-y))/(z*2) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [eq,norm_div,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply le_trans (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add ha hc)) (by positivity))
  change (C+C)/_ ≤ _
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

theorem shift_bound (b : ℕ) (ε : ℕ → Bool) (k : ℕ) (p : Point) :
    ‖value b ε k (TMError.scale b p) - value b ε k p‖ ≤ 2/((2^k:ℕ):ℝ) := by
  have he (D l : ℤ) : scalar D l (TMError.scale b p) = (b:ℝ)*scalar D l p := by
    simp only [scalar,TMAligned.dot,TMError.scale]
    push_cast
    ring
  rw [value_eq,value_eq,he,← sub_div,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (total_shift _ _ _) (by positivity)

variable (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) {l : Filter ℕ}

theorem zero (ht : Tendsto r l atTop) (f : (ℕ → Bool) → ℕ → ℂ) (C : ℝ)
    (h : ∀ ε k, ‖f ε k‖ ≤ C/((2^k:ℕ):ℝ)) :
    Tendsto (fun k => f (e k) (r k)) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => h (e k) (r k)) (tendsto_const_nhds.div_atTop (TMRealReadout.powers.comp ht)))

theorem step (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) {l : Filter ℕ}
    (ht : Tendsto r l atTop) (p : Point) :
    Tendsto (fun k => value b (e k) (r k+1) p -
      (value b (e k) (r k) (rowStep (e k (r k)) false p) +
       value b (e k) (r k) (rowStep (e k (r k)) true p)) / 2) l (𝓝 0) :=
  zero e r ht (fun ε k => value b ε (k+1) p - (value b ε k (rowStep (ε k) false p) +
    value b ε k (rowStep (ε k) true p)) / 2) _ (fun ε k => step_bound hb ε k p)

theorem shift (_hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) {l : Filter ℕ}
    (ht : Tendsto r l atTop) (p : Point) :
    Tendsto (fun k => value b (e k) (r k) (TMError.scale b p) - value b (e k) (r k) p)
      l (𝓝 0) :=
  zero e r ht (fun ε k => value b ε k (TMError.scale b p) - value b ε k p) _
    (fun ε k => shift_bound b ε k p)

theorem transfer (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) {l : Filter ℕ}
    (ht : Tendsto r l atTop) (h : ℤ) :
    Tendsto (fun k => periodic b (e k) h (r k) - orbit b (τ b (e k) ^ 2) h (r k)) l (𝓝 0) :=
  zero e r ht (fun ε k => periodic b ε h k - orbit b (τ b ε ^ 2) h k) _
    (fun ε k => TMRealReadout.difference hb ε h k)

theorem vanish (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) {l : Filter ℕ}
    (ht : Tendsto r l atTop) (h : ℤ) (ht' : Tendsto (fun k => periodic b (e k) h (r k)) l (𝓝 0)) :
    Tendsto (fun k => orbit b (τ b (e k) ^ 2) h (r k)) l (𝓝 0) := by
  simpa using ht'.sub (transfer hb e r ht h)

end TMVaryOrbit
