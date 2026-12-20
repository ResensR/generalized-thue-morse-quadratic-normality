import TMRealReadout
import TMCopies

/-!
# Fourier recursion of the actual periodic law

A single integer lift at r = 1 controls every frequency along the b-orbit.
The one-step discrepancy grows geometrically but its total stays bounded.
The stationarity discrepancy is a telescoping endpoint difference.
-/
noncomputable section
namespace TMFourierOrbit
open TMProduct Filter Topology Finset TMGeometry TMLiftStep
open TMCopies (phase phase_add phase_int norm_phase)
open TMAligned (dot)
variable {b : ℕ}

def value (b : ℕ) (ε : ℕ → Bool) (k : ℕ) (p : ℤ × ℤ) :=
  TMRealReadout.periodic b ε (p.1 + (X b k-2)*p.2) k

def scalar (D L : ℤ) (p : Point) : ℝ :=
  (dot p (z D L 1):ℝ) / (den D:ℝ)

def total (b n : ℕ) (x : ℝ) := ∑ j ∈ range n, phase ((b:ℝ)^j*x)

theorem value_eq (b : ℕ) (ε : ℕ → Bool) (k : ℕ) (p : Point) :
    value b ε k p = total b (2^k) (scalar (X b k) (L b ε k) p) / ((2^k:ℕ):ℂ) := by
  unfold value TMRealReadout.periodic TMRealReadout.orbit total
  congr 1
  refine sum_congr rfl ?_
  intro j _
  apply congrArg phase
  unfold TMRealReadout.ξ scalar den z dot
  dsimp only
  push_cast
  ring

private theorem lift_dot (a c : Bool) (D L : ℤ) (p : Point) :
    nextR c D 1 * dot p (z (D^2) (nextL a D L) 1) =
      (D+1)^2 * dot (rowStep a c p) (z D L 1) + dot p (error a c D L 1)
      + den (D^2) * dot p (carry a c D L 1) := by
  have hz (d l r : ℤ) : r * dot p (z d l 1) = dot p (z d l r) := by
    simp only [dot,z]
    ring
  rw [hz, lift_exact]
  cases c <;> cases a <;> simp [dot,TMError.add,TMError.scale,rowStep,coeff,TMKernel.step] <;> ring

private theorem dot_abs (p x : Point) :
    (dot p x).natAbs ≤ TMContraction.norm p * TMError.norm x := by
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul]
  unfold TMContraction.norm TMError.norm
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
    (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

theorem one_step (a c : Bool) {D L : ℤ} (hd : 2 ≤ D) (hl : 0 ≤ L)
    (hu : L ≤ D-1) (p : Point) :
    ∃ m : ℤ, |(nextR c D 1:ℝ) * scalar (D^2) (nextL a D L) p -
      scalar D L (rowStep a c p) - m| ≤ 8*(TMContraction.norm p:ℝ)/(D:ℝ) := by
  refine ⟨dot p (carry a c D L 1),?_⟩
  have h1 : 0 < (den D:ℝ) := by exact_mod_cast TMReadout.den_pos hd
  have h2 : 0 < (den (D^2):ℝ) := by exact_mod_cast TMReadout.den_pos (nextD_bound hd)
  have h3 : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have exactLift : (nextR c D 1:ℝ) * scalar (D^2) (nextL a D L) p -
      scalar D L (rowStep a c p) - (dot p (carry a c D L 1):ℝ) =
      (dot p (error a c D L 1):ℝ) / (den (D^2):ℝ) := by
    unfold scalar
    rw [← mul_div_assoc,← Int.cast_mul,lift_dot]
    rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul]
    field_simp
    rw [den_sq, Int.cast_mul]
    ring
  rw [exactLift,abs_div,abs_of_pos h2,div_le_div_iff₀ h2 h3]
  have hdot : |(dot p (error a c D L 1):ℝ)| ≤
      (TMContraction.norm p:ℝ)*(TMError.norm (error a c D L 1):ℝ) := by
    simpa using (show ((dot p (error a c D L 1)).natAbs:ℝ) ≤
      (TMContraction.norm p:ℝ)*(TMError.norm (error a c D L 1):ℝ) by exact_mod_cast dot_abs _ _)
  have hbound : (D:ℝ)*(TMError.norm (error a c D L 1):ℝ) ≤ 8*(den (D^2):ℝ) := by
    exact_mod_cast error_bound a c (r:=1) (R:=D) hd hl hu (by decide) (by omega) (by simp)
  apply le_trans (mul_le_mul_of_nonneg_right hdot h3.le)
  rw [mul_assoc, mul_comm _ (D:ℝ), mul_comm 8, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

theorem total_shift (b n : ℕ) (x : ℝ) :
    ‖total b n ((b:ℝ)*x) - total b n x‖ ≤ 2 := by
  let f := fun j : ℕ => phase ((b:ℝ)^j*x)
  have he : total b n ((b:ℝ)*x) - total b n x = f n - f 0 := by
    have hs : total b n ((b:ℝ)*x) = ∑ j ∈ range n, f (j+1) := by
      simp [total,f,pow_succ,mul_assoc]
    have ht : total b n x = ∑ j ∈ range n, f j := rfl
    rw [hs,ht,← sum_sub_distrib,sum_range_sub]
  rw [he]
  exact (norm_sub_le _ _).trans (by simp [f,norm_phase,one_add_one_eq_two])

theorem shift (_hb : 2 ≤ b) (ε : ℕ → Bool) (p : Point) :
    Tendsto (fun k => value b ε k (TMError.scale b p) - value b ε k p) atTop (𝓝 0) := by
  have he (D l : ℤ) : scalar D l (TMError.scale b p) = (b:ℝ)*scalar D l p := by
    simp only [scalar,dot,TMError.scale]
    push_cast
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun k : ℕ => (2:ℝ)/((2^k:ℕ):ℝ)) ?_
    (tendsto_const_nhds.div_atTop TMRealReadout.powers)
  intro k
  rw [value_eq,value_eq,he,← sub_div,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (total_shift _ _ _) (by positivity)


theorem total_perturb (hb : 2 ≤ b) (n : ℕ) (x y : ℝ) (m : ℤ) :
    ‖total b n x - total b n y‖ ≤ 4*Real.pi*|x-y-m| * (b:ℝ)^n := by
  rw [total,total,← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (TMRealReadout.geometric hb n)
    (by positivity : 0 ≤ 4*Real.pi*|x-y-m|))
  rw [mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  have hz : phase ((b:ℝ)^j*y + (b:ℝ)^j*m) = phase ((b:ℝ)^j*y) := by
    rw [phase_add,show (b:ℝ)^j*m = (((b:ℤ)^j*m:ℤ):ℝ) by push_cast; rfl, phase_int,mul_one]
  rw [← hz]
  apply le_trans (TMRealReadout.phase_lipschitz _ _)
  rw [show (b:ℝ)^j*x - ((b:ℝ)^j*y+(b:ℝ)^j*m) = (b:ℝ)^j*(x-y-m) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^j)]
  exact le_of_eq (by ring)

theorem split (b n : ℕ) (x : ℝ) :
    total b (n*2) x = total b n ((b:ℝ)^n*x) + total b n x := by
  rw [total,Nat.mul_two,sum_range_add,add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_add,mul_comm ((b:ℝ)^n),mul_assoc]

theorem branch_bound (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) (p : Point) (c : Bool) :
    ‖total b (2^k) ((nextR c (X b k) 1 : ℝ) * scalar (X b (k+1)) (L b ε (k+1)) p) -
      total b (2^k) (scalar (X b k) (L b ε k) (rowStep (ε k) c p))‖ ≤
      4*Real.pi*(8*(TMContraction.norm p:ℝ)) := by
  have hD : 2 ≤ X b k := by have := X_ge hb k; omega
  obtain ⟨hl,hu⟩ := L_strict hb ε k
  obtain ⟨m,hm⟩ := one_step (ε k) c hD hl.le hu p
  have he : L b ε (k+1) = nextL (ε k) (X b k) (L b ε k) := by
    rw [L]
    cases ε k <;> simp [nextL,sign,sub_eq_add_neg]
  rw [X_succ,he]
  apply le_trans (total_perturb hb _ _ _ m)
  rw [mul_assoc,show (b:ℝ)^(2^k) = (X b k:ℝ) by simp [X]]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by linarith [X_two hb k] : (0:ℝ)<X b k)).mp hm)
    (by positivity)

theorem step (hb : 2 ≤ b) (ε : ℕ → Bool) (p : Point) :
    Tendsto (fun k => value b ε (k+1) p - (value b ε k (rowStep (ε k) false p) +
      value b ε k (rowStep (ε k) true p)) / 2) atTop (𝓝 0) := by
  let C := 4*Real.pi*(8*(TMContraction.norm p:ℝ))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun k : ℕ => C/((2^k:ℕ):ℝ)) ?_
    (tendsto_const_nhds.div_atTop TMRealReadout.powers)
  intro k
  have ha := branch_bound hb ε k p false
  have hc := branch_bound hb ε k p true
  simp only [nextR, Bool.false_eq_true, ↓reduceIte, mul_one, Int.cast_one, one_mul,
    show (X b k:ℝ) = (b:ℝ)^(2^k) by simp [X]] at ha hc
  rw [value_eq,value_eq,value_eq,Nat.pow_succ,split,Nat.cast_mul,Nat.cast_ofNat]
  have eq (u v w y z : ℂ) :
      (u+v)/(z*2) - (w/z + y/z)/2 = ((u-w)+(v-y))/(z*2) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [eq,norm_div,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply le_trans (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add ha hc)) (by positivity))
  change (C+C)/_ ≤ _
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)


theorem value_theta (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) (p : Point) :
    value b ε k p = (∑ j ∈ range (2^k), phase (TMCopies.theta b ε k (j+1) p.1 p.2)) /
      ((2^k:ℕ):ℂ) := by
  rw [value_eq,total]
  refine congrArg (fun x : ℂ => x / ((2^k:ℕ):ℂ)) ?_
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  apply congrArg phase
  rw [TMCopies.theta_eq hb,scalar,dot,z,den,
    show 2^k-1-j = 2^k-(j+1) by omega]
  dsimp only
  push_cast
  ring

end TMFourierOrbit
