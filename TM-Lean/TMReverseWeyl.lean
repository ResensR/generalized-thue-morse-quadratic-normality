import TMWindowsNormal
import TMFourierOrbit
import TMVaryWeyl

/-!
# The low side of the periodic law

The second component reads the reversed square at the unit end of the
b-adic prefix. Its distance to the ordinary real quotient with denominator
X is at most 1/X. This error, as well as any fixed multiple of it, is
negligible after averaging all the positions of that prefix.
-/
noncomputable section
namespace TMReverseWeyl
open TMRealReadout TMProduct Filter Topology Finset

variable {b : ℕ}

theorem orbit_bound (hb : 2 ≤ b) (k : ℕ) (h : ℤ)
    {x y C : ℝ} (hC : 0 ≤ C) (he : |x-y| ≤ C/(X b k:ℝ)) :
    ‖orbit b x h k - orbit b y h k‖ ≤
      4 * Real.pi * |(h:ℝ)| * C / ((2^k:ℕ):ℝ) := by
  have hx : 0 < (b:ℝ)^(2^k) := by positivity
  simp only [X, Int.cast_pow,Int.cast_natCast] at he
  unfold orbit
  rw [← sub_div,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  let D := 4*Real.pi*|(h:ℝ)| *(C/(b:ℝ)^(2^k))
  apply le_trans (b := ∑ j ∈ range (2^k), D * (b:ℝ)^j)
  · apply sum_le_sum
    intro j _
    apply le_trans (phase_lipschitz _ _)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^j)]
    unfold D
    calc
      _ ≤ 4*Real.pi*(|(h:ℝ)| *((b:ℝ)^j*(C/(b:ℝ)^(2^k)))) := by gcongr
      _ = _ := by ring
  · rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (geometric hb _) (by unfold D; positivity))
    unfold D
    exact le_of_eq (by field_simp)

def low (b : ℕ) (e : ℕ → Bool) (k : ℕ) : ℝ :=
  ((X b k:ℝ)-2)*ξ b e k

theorem low_error (hb : 2 ≤ b) (e : ℕ → Bool) (k : ℕ) :
    |(L b e k:ℝ)^2 / (X b k:ℝ) - low b e k| ≤ 1 / (X b k:ℝ) := by
  have hx := X_two hb k
  have hpos : (0:ℝ) < X b k := by linarith
  have hq : (0:ℝ) < (X b k:ℝ)-1 := by linarith
  have hl : 0 < (L b e k:ℝ) := by exact_mod_cast (L_strict hb e k).1
  have hbnd : (L b e k:ℝ) ≤ (X b k:ℝ)-1 := by exact_mod_cast (L_strict hb e k).2
  have hξ : ξ b e k ≤ 1 := (div_le_one (by positivity : 0 < ((X b k:ℝ)-1)^2)).mpr
    (pow_le_pow_left₀ hl.le hbnd 2)
  have he : (L b e k:ℝ)^2 / (X b k:ℝ) - low b e k = ξ b e k / (X b k:ℝ) := by
    unfold low ξ
    field_simp
    ring
  rw [he,abs_of_nonneg (by unfold ξ; positivity)]
  exact div_le_div_of_nonneg_right hξ hpos.le

theorem low_eq (b : ℕ) (e : ℕ → Bool) (k : ℕ) (h : ℤ) :
    TMFourierOrbit.value b e k (0,h) = orbit b (low b e k) h k := by
  unfold TMFourierOrbit.value periodic orbit
  apply congrArg (fun z : ℂ => z / ((2^k : ℕ) : ℂ))
  apply sum_congr rfl
  intro j _
  apply congrArg phase
  unfold low
  dsimp only
  push_cast
  ring

theorem vanish (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (x : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ k, |x k - (L b (e k) (r k):ℝ)^2 / (X b (r k):ℝ)| ≤ C / (X b (r k):ℝ))
    (h : ℤ)
    (hw : Tendsto (fun k => TMFourierOrbit.value b (e k) (r k) (0,h)) atTop (𝓝 0)) :
    Tendsto (fun k => orbit b (x k) h (r k)) atTop (𝓝 0) := by
  simp only [low_eq] at hw
  have ht : Tendsto (fun k => orbit b (x k) h (r k) - orbit b (low b (e k) (r k)) h (r k))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun k => 4 * Real.pi * |(h:ℝ)| * (C+1) / ((2^(r k):ℕ):ℝ))
    · intro k
      apply orbit_bound hb _ _ (by positivity)
      rw [add_div]
      exact (abs_sub_le _ _ _).trans (add_le_add (hx k) (low_error hb _ _))
    · exact tendsto_const_nhds.div_atTop (powers.comp hr)
  simpa using ht.add hw

theorem regular (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (x : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ k, |x k - (L b (e k) (r k):ℝ)^2 / (X b (r k):ℝ)| ≤ C / (X b (r k):ℝ))
    (hw : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun k => TMFourierOrbit.value b (e k) (r k) (0,h)) atTop (𝓝 0)) :
    TMWindowsNormal.Regular b x (fun k => 2^(r k)) :=
  TMVaryWeyl.moving hb x r (fun h hh => vanish hb e r hr x hC hx h (hw h hh))

end TMReverseWeyl
