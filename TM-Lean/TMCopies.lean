import TMPhysical

/-!
§6.2, Fourier cancellation over a terminal run of copies.
Indices are ordinary positions from one upwards. The phases in each
column form a geometric sum with the exact pre-copy sum coordinate.
-/
noncomputable section
namespace TMCopies
open Finset TMProduct TMPhysical

def phase (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * t) * Complex.I)

def theta (b : ℕ) (ε : ℕ → Bool) (k i : ℕ) (p q : ℤ) : ℝ :=
  ((p:ℝ) * (point b ε k i).1 + (q:ℝ) * (point b ε k i).2) / modulus b k

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem phase_int (n : ℤ) : phase (n:ℝ) = 1 := by
  unfold phase
  push_cast
  rw [show 2 * (Real.pi:ℂ) * (n:ℂ) * Complex.I =
    (n:ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_intCast_mul,
    Complex.exp_two_pi_mul_I, one_zpow]

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem theta_eq {b : ℕ} (_hb : 2 ≤ b) (ε : ℕ → Bool) (k i : ℕ) (p q : ℤ) :
    theta b ε k i p q =
      ((p:ℝ)+q*((X b k:ℝ)-2)) * (b:ℝ)^(2^k-i) *
      ((L b ε k:ℝ)^2/((X b k:ℝ)-1)^2) := by
  unfold theta point modulus TMLiftStep.z TMLiftStep.den
  dsimp only
  have hq : (((X b k-1)^2).toNat:ℝ) = (((X b k-1)^2 : ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sq_nonneg (X b k-1))
  rw [hq]
  push_cast
  ring

theorem ratio_eq {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k g : ℕ)
    (copy : ∀ j < g, ε (k+j) = false) :
    (L b ε (k+g):ℝ)^2 / ((X b (k+g):ℝ)-1)^2 =
      (L b ε k:ℝ)^2 / ((X b k:ℝ)-1)^2 := by
  induction g with
  | zero => rfl
  | succ g ih =>
    specialize ih (fun j hj => copy j (by omega))
    have hx := X_two hb (k+g)
    have hn : (X b (k+g):ℝ)+1 ≠ 0 := by linarith
    rw [← ih,← Nat.add_assoc,L,X_succ,copy g (by omega)]
    simp only [sign, Bool.false_eq_true, ↓reduceIte]
    push_cast
    rw [show (X b (k+g):ℝ)^2 - 1 = ((X b (k+g):ℝ)+1)*((X b (k+g):ℝ)-1) by ring,
      mul_pow,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ hn)]

theorem pow_step (D : ℤ) (n : ℕ) :
    (D:ℝ)^n = 1 + ((TMAlgebra.copies D n:ℤ):ℝ) * ((D:ℝ)-1) := by
  have h := congrArg (Int.cast (R:=ℝ)) (TMAlgebra.geometric D n)
  push_cast at h
  linarith

private theorem step_aux (D L r p q : ℤ) (h : 2 ≤ (D:ℝ)) (n t : ℕ) :
    ∃ z : ℤ,
      ((p:ℝ)+q*((D:ℝ)^t-2))*((D:ℝ)^n*r)*((L:ℝ)^2/((D:ℝ)-1)^2) =
      ((p:ℝ)+q*((D:ℝ)^t-2))*((D:ℝ)^(n+1)*r)*((L:ℝ)^2/((D:ℝ)-1)^2) +
      (((q-p:ℤ):ℝ)+(q-p:ℤ)*((D:ℝ)-2))*r*((L:ℝ)^2/((D:ℝ)-1)^2) + z := by
  refine ⟨-(r*L^2*((p-q)*TMAlgebra.copies D n + q*TMAlgebra.copies D t*D^n)),?_⟩
  have hn : (D:ℝ)-1 ≠ 0 := by linarith
  push_cast
  rw [pow_succ (D:ℝ) n,pow_step D t,pow_step D n]
  field_simp
  ring

theorem adjacent {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k g : ℕ)
    (copy : ∀ j < g, ε (k+j) = false) (p q : ℤ) {i d : ℕ}
    (hi : i ≤ 2^k) (hd : d+1 < 2^g) :
    phase (theta b ε (k+g) (i+(d+1)*2^k) p q) =
      phase (theta b ε (k+g) (i+d*2^k) p q) * phase (theta b ε k i (q-p) (q-p)) := by
  let n := 2^g - (d+2)
  have he : 2^(k+g) = n*2^k + (d+2)*2^k := by
    rw [← add_mul,show n+(d+2)=2^g by unfold n; omega,pow_add,mul_comm]
  have a : 2^(k+g) - (i+(d+1)*2^k) = 2^k * n + (2^k-i) := by
    rw [he,mul_comm _ n,add_mul,add_mul]
    omega
  have c : 2^(k+g) - (i+d*2^k) = 2^k * (n+1) + (2^k-i) := by
    rw [he,mul_comm _ (n+1),add_mul,add_mul]
    omega
  obtain ⟨z,hz⟩ := step_aux (X b k) (L b ε k) ((b:ℤ)^(2^k-i)) p q (X_two hb k) n (2^g)
  push_cast at hz
  rw [theta_eq hb,theta_eq hb,theta_eq hb,ratio_eq hb ε k g copy,X_add,Int.cast_pow,
      a,c,pow_add,pow_add (b:ℝ) (2^k*(n+1)),pow_mul,pow_mul (b:ℝ) (2^k) (n+1),
      show (b:ℝ)^(2^k) = (X b k:ℝ) by simp [X],hz,phase_add,phase_int,mul_one,phase_add, Int.cast_sub]

def column (b : ℕ) (ε : ℕ → Bool) (k g i : ℕ) (p q : ℤ) : ℂ :=
  ∑ d ∈ range (2^g), phase (theta b ε (k+g) (i+d*2^k) p q)

theorem geometric {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k g : ℕ)
    (copy : ∀ j < g, ε (k+j) = false) (p q : ℤ) {i : ℕ} (hi : i ≤ 2^k) :
    column b ε k g i p q = phase (theta b ε (k+g) i p q) *
      ∑ d ∈ range (2^g), phase (theta b ε k i (q-p) (q-p)) ^ d := by
  rw [column,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro d hd
  rw [mem_range] at hd
  induction d with
  | zero => simp
  | succ d ih =>
    rw [adjacent hb ε k g copy p q hi hd, ih (by omega), pow_succ,mul_assoc]

theorem cancel {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k g : ℕ)
    (copy : ∀ j < g, ε (k+j) = false) (p q : ℤ) {i : ℕ} (hi : i ≤ 2^k) :
    ‖column b ε k g i p q‖ * ‖phase (theta b ε k i (q-p) (q-p)) - 1‖ ≤ 2 := by
  rw [geometric hb ε k g copy p q hi, norm_mul, norm_phase, one_mul, ← norm_mul,
    geom_sum_mul]
  apply le_trans (norm_sub_le _ _)
  rw [norm_pow,norm_phase,one_pow,norm_one]
  norm_num

theorem split_range (M t : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ range (t*M), f (n+1)) =
      ∑ i ∈ range M, ∑ d ∈ range t, f ((i+1)+d*M) := by
  rw [sum_comm]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    rw [Nat.add_comm (t*M) i, Nat.add_right_comm]

def resonantCount (b : ℕ) (ε : ℕ → Bool) (k : ℕ) (h : ℤ) (δ : ℝ) :=
  ((range (2^k)).filter (fun i => ‖phase (theta b ε k (i+1) h h) - 1‖ < δ)).card

theorem bound {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k g : ℕ)
    (copy : ∀ j < g, ε (k+j) = false) (p q : ℤ) (δ : ℝ) (hδ : 0 < δ) :
    ‖∑ i ∈ range (2^(k+g)), phase (theta b ε (k+g) (i+1) p q)‖ ≤
      (2:ℝ)^g * resonantCount b ε k (q-p) δ + 2 * (2:ℝ)^k / δ := by
  rw [pow_add, Nat.mul_comm (2^k), split_range _ _ (fun j => phase (theta b ε (k+g) j p q))]
  refine le_trans (norm_sum_le _ _) ?_
  let P := fun i => ‖phase (theta b ε k (i+1) (q-p) (q-p)) - 1‖ < δ
  calc
    _ ≤ ∑ i ∈ range (2^k), ((if P i then (2:ℝ)^g else 0) + 2 / δ) := by
      refine sum_le_sum ?_
      intro i hi
      change ‖column b ε k g (i+1) p q‖ ≤ _
      by_cases h : P i
      · rw [ite_eq_left h]
        apply le_trans _ (le_add_of_nonneg_right (by positivity))
        unfold column
        apply le_trans (norm_sum_le _ _)
        simp
      · rw [ite_eq_right h,zero_add,le_div_iff₀ hδ]
        exact le_trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) (norm_nonneg _))
          (cancel hb ε k g copy p q (mem_range.mp hi))
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
        nsmul_eq_mul]
      push_cast
      change (resonantCount b ε k (q-p) δ:ℝ) * _ + _ = _
      ring

end TMCopies
