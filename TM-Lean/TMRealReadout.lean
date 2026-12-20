import TMExclude

/-!
# Fourier averages for actual high digits

The geometric series in the digit position exactly cancels the exponential
scale of the periodic approximation. All estimates are uniform in the mask.
-/
noncomputable section
namespace TMRealReadout
open TMProduct Filter Topology Finset

variable {b : ℕ}

def orbit (b : ℕ) (x : ℝ) (h : ℤ) (k : ℕ) : ℂ :=
  (∑ j ∈ range (2^k), Complex.exp ((↑(2*Real.pi*((h:ℝ)*((b:ℝ)^j*x))):ℂ) * Complex.I)) /
    ((2^k:ℕ):ℂ)

def ξ (b : ℕ) (ε : ℕ → Bool) (k : ℕ) : ℝ := (L b ε k:ℝ)^2 / ((X b k:ℝ)-1)^2

def periodic (b : ℕ) (ε : ℕ → Bool) (h : ℤ) (k : ℕ) : ℂ := orbit b (ξ b ε k) h k

def phase (x : ℝ) : ℂ := Complex.exp ((↑(2*Real.pi*x):ℂ) * Complex.I)

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ 4*Real.pi*|x-y| := by
  let z : ℂ := (↑(2*Real.pi*(x-y)):ℂ)*Complex.I
  have he : phase x - phase y = (Complex.exp z - 1)*phase y := by
    rw [sub_mul, one_mul]
    unfold phase
    rw [← Complex.exp_add]
    unfold z
    push_cast
    congr 2
    ring
  have hz : ‖z‖ = 2*Real.pi*|x-y| := by
    rw [show z = _ from rfl, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  by_cases h : ‖z‖ ≤ 1
  · rw [he, norm_mul, phase_norm, mul_one]
    exact (Complex.norm_exp_sub_one_le h).trans_eq (by rw [hz]; ring)
  · apply le_trans (norm_sub_le _ _)
    rw [phase_norm,phase_norm]
    linarith

theorem geometric (hb : 2 ≤ b) (n : ℕ) :
    (∑ j ∈ range n, (b:ℝ)^j) ≤ (b:ℝ)^n := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  calc
    _ ≤ (∑ j ∈ range n, (b:ℝ)^j) * ((b:ℝ)-1) :=
      le_mul_of_one_le_right (sum_nonneg fun _ _ => by positivity) (by linarith)
    _ ≤ _ := by rw [geom_sum_mul]; linarith

theorem difference (hb : 2 ≤ b) (ε : ℕ → Bool) (h : ℤ) (k : ℕ) :
    ‖periodic b ε h k - orbit b (τ b ε ^ 2) h k‖ ≤ 16 * Real.pi * |(h:ℝ)| / ((2^k:ℕ):ℝ) := by
  have he : |ξ b ε k - τ b ε ^ 2| ≤ 4 / (b:ℝ)^(2^k) := by
    simpa only [ξ, TMExclude.periodic, div_pow, X, Int.cast_pow, Int.cast_natCast] using
      TMExclude.periodic_error hb ε k
  have hx : 0 < (b:ℝ)^(2^k) := by have : 0 < b := by omega
                                  positivity
  unfold periodic orbit
  rw [← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  let C := 4 * Real.pi * |(h:ℝ)| * (4 / (b:ℝ)^(2^k))
  apply le_trans (b := ∑ j ∈ range (2^k), C * (b:ℝ)^j)
  · apply sum_le_sum
    intro j _
    apply le_trans (phase_lipschitz _ _)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^j)]
    unfold C
    calc
      _ ≤ 4*Real.pi*(|(h:ℝ)| *((b:ℝ)^j*(4 / (b:ℝ)^(2^k)))) := by gcongr
      _ = _ := by ring
  · rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (geometric hb _) (by unfold C; positivity))
    unfold C
    exact le_of_eq (by field_simp; ring)

theorem powers : Tendsto (fun k : ℕ => ((2^k : ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))

theorem transfer (hb : 2 ≤ b) (ε : ℕ → Bool) (h : ℤ) :
    Tendsto (fun k => periodic b ε h k - orbit b (τ b ε ^ 2) h k) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (difference hb ε h) (tendsto_const_nhds.div_atTop powers))

theorem vanish (hb : 2 ≤ b) (ε : ℕ → Bool) (h : ℤ) (ht : Tendsto (periodic b ε h) atTop (𝓝 0)) :
    Tendsto (orbit b (τ b ε ^ 2) h) atTop (𝓝 0) := by
  simpa using ht.sub (transfer hb ε h)

end TMRealReadout
