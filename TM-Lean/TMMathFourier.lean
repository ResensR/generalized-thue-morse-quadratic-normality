import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Finite Parseval and the truncated Fourier estimate of §2

The finite group is arbitrary. In the digit application it is the d-fold
product of ZMod (b^m). A retained conditional row p is not renormalized.
The good and exceptional masses on a dual character are kept separately,
so exceptional paths may depend on the tested frequency.
-/

noncomputable section
namespace TMMathFourier
open Finset
open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized Fourier coefficient of a real row on a finite group. -/
def coeff (p : G → ℝ) (χ : AddChar G ℂ) : ℂ := ∑ x, (p x : ℂ) * χ x

private theorem expand_norm (p : G → ℝ) (χ : AddChar G ℂ) :
    ((‖coeff p χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, ((p x : ℂ) * (p y : ℂ)) * χ (x - y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold coeff
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  ac_rfl

/-- Finite Parseval, with the cardinal factor on the spatial side. -/
theorem parseval (p : G → ℝ) :
    (∑ χ : AddChar G ℂ, ‖coeff p χ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ x, (p x)^2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [expand_norm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  rw [Finset.sum_eq_single x]
  · simp [pow_two, mul_comm]
  · intro y _ h
    simp [sub_ne_zero.mpr (Ne.symm h)]
  · simp

/-- The energy of the retained row is at most its atom cap times its mass. -/
theorem capped_energy (p : G → ℝ) (δ : ℝ)
    (lo : ∀ x, 0 ≤ p x) (hi : ∀ x, p x ≤ δ) :
    (∑ χ : AddChar G ℂ, ‖coeff p χ‖ ^ 2) ≤
      (Fintype.card G : ℝ) * (δ * ∑ x, p x) := by
  rw [parseval]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hi x) (lo x)

theorem coeff_le_one (p : G → ℝ) (lo : ∀ x, 0 ≤ p x)
    (mass : (∑ x, p x) ≤ 1) (χ : AddChar G ℂ) : ‖coeff p χ‖ ≤ 1 := by
  apply le_trans (norm_sum_le _ _) (le_trans _ mass)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_mul, χ.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (lo x)]


/-- Transfer a cap on individual dual atoms, allowing an exceptional part
of mass at most η. Nothing is renormalized after the exception is removed. -/
theorem atom_cap (p : G → ℝ) (law bad : AddChar G ℂ → ℝ) {δ A η : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (lo : ∀ x, 0 ≤ p x) (hi : ∀ x, p x ≤ δ) (mass : (∑ x, p x) ≤ 1)
    (hb : ∀ χ, 0 ≤ bad χ) (exc : (∑ χ, bad χ) ≤ η)
    (cap : ∀ χ, law χ ≤ bad χ + A) :
    (∑ χ, law χ * ‖coeff p χ‖ ^ 2) ≤ η + A * (Fintype.card G * δ) := by
  have point (χ : AddChar G ℂ) :
      law χ * ‖coeff p χ‖ ^ 2 ≤ bad χ + A * ‖coeff p χ‖ ^ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (cap χ) (sq_nonneg _))
    rw [add_mul]
    apply add_le_add_left
    exact mul_le_of_le_one_right (hb χ)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) (coeff_le_one p lo mass χ) 2)
  apply le_trans (Finset.sum_le_sum fun χ _ => point χ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add exc
  apply mul_le_mul_of_nonneg_left _ hA
  apply le_trans (capped_energy p δ lo hi)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ mass) (Nat.cast_nonneg _)

variable {I V : Type*} [Fintype I] [Fintype V]

/-- Weighted Cauchy–Schwarz for finite subprobability averages. -/
theorem avg_sq (q : I → ℝ) (f : I → ℂ) (hq : ∀ i, 0 ≤ q i)
    (mq : (∑ i, q i) ≤ 1) :
    ‖∑ i, (q i : ℂ) * f i‖ ^ 2 ≤ ∑ i, q i * ‖f i‖ ^ 2 := by
  have eq (i : I) : ‖(q i : ℂ) * f i‖ = Real.sqrt (q i) * (Real.sqrt (q i) * ‖f i‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq i),
      ← mul_assoc, ← sq, Real.sq_sqrt (hq i)]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp_rw [eq]
  apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (q i) * ‖f i‖))
  simp_rw [mul_pow, Real.sq_sqrt (hq _)]
  exact mul_le_of_le_one_left (sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)) mq

open scoped Classical in
/-- Mass of a character after the path is mapped to the dual group. -/
def freqMass (q : I → ℝ) (freq : I → AddChar G ℂ) (χ : AddChar G ℂ) : ℝ :=
  ∑ i, if freq i = χ then q i else 0

theorem freq_sum (q : I → ℝ) (freq : I → AddChar G ℂ) (f : AddChar G ℂ → ℝ) :
    (∑ i, q i * f (freq i)) = ∑ χ, freqMass q freq χ * f χ := by
  classical
  unfold freqMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- The finite part of the Fourier estimate of §2. I indexes paths, V
indexes suffixes. The phases may vary with the path, but the suffix masses
and retained conditional rows must be common to all paths. -/
theorem finite_fourier_bound
    (q : I → ℝ) (w : V → ℝ) (p : V → G → ℝ)
    (freq : I → AddChar G ℂ) (phase : I → V → ℂ) (bad : AddChar G ℂ → ℝ)
    {δ A η : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hq : ∀ i, 0 ≤ q i) (mq : (∑ i, q i) ≤ 1)
    (hw : ∀ v, 0 ≤ w v) (mw : (∑ v, w v) = 1)
    (lo : ∀ v x, 0 ≤ p v x) (hi : ∀ v x, p v x ≤ δ) (mass : ∀ v, (∑ x, p v x) ≤ 1)
    (hu : ∀ i v, ‖phase i v‖ = 1)
    (hb : ∀ χ, 0 ≤ bad χ) (exc : (∑ χ, bad χ) ≤ η)
    (cap : ∀ χ, freqMass q freq χ ≤ bad χ + A) :
    ‖∑ i, (q i : ℂ) * ∑ v, (w v : ℂ) * (phase i v * coeff (p v) (freq i))‖ ≤
      Real.sqrt (η + A * (Fintype.card G * δ)) := by
  let f (i : I) := ∑ v, (w v : ℂ) * (phase i v * coeff (p v) (freq i))
  have cond (i : I) : ‖f i‖ ^ 2 ≤ ∑ v, w v * ‖coeff (p v) (freq i)‖ ^ 2 := by
    have h := avg_sq w (fun v => phase i v * coeff (p v) (freq i)) hw mw.le
    simp_rw [norm_mul (phase i _), hu i, one_mul] at h
    exact h
  have row (v : V) : (∑ i, q i * ‖coeff (p v) (freq i)‖ ^ 2) ≤
      η + A * (Fintype.card G * δ) := by
    rw [freq_sum q freq (fun χ => ‖coeff (p v) χ‖ ^ 2)]
    exact atom_cap (p v) _ bad hδ hA (lo v) (hi v) (mass v) hb exc cap
  apply Real.le_sqrt_of_sq_le
  apply le_trans (avg_sq q f hq mq)
  apply le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cond i) (hq i))
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v, w v * (∑ i, q i * ‖coeff (p v) (freq i)‖ ^ 2) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
      exact mul_left_comm _ _ _
    _ ≤ ∑ v, w v * (η + A * (Fintype.card G * δ)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (row v) (hw v)
    _ = _ := by rw [← Finset.sum_mul, mw, one_mul]

end TMMathFourier
