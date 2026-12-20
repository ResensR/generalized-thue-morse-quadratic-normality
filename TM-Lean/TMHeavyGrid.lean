import TMPlanar

/-!
High values along a digit trajectory are exponentially rare on the grid.
Each high observation contributes M² instead of 1. At a backward step,
the M² preimages have total weight at most (L+1) M² by the row energy.
-/
noncomputable section
namespace TMHeavyGrid
open Finset
open scoped Classical

def grid (M R k : ℕ) := range (R*M^k) ×ˢ range (R*M^k)

def times (f : ℝ × ℝ → ℂ) (δ : ℝ) (M R k : ℕ) (p : ℕ × ℕ) :=
  ((range k).filter (fun t =>
    δ ≤ ‖f ((M:ℝ)^t*p.1/↑(R*M^k),(M:ℝ)^t*p.2/↑(R*M^k))‖)).card

def good (f : ℝ × ℝ → ℂ) (δ : ℝ) (M R l : ℕ) (p : ℕ × ℕ) :=
  3*l ≤ times f δ M R (4*l) p

def weight (f : ℝ × ℝ → ℂ) (δ : ℝ) (M R k : ℕ) (p : ℕ × ℕ) :=
  (M^2)^(times f δ M R k p)

def mult (M : ℕ) (δ : ℝ) (z : ℂ) := if δ ≤ ‖z‖ then M^2 else 1

variable {M R : ℕ}

private theorem rectangles (N : ℕ) (F : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range (N*m), F i) =
    ∑ i ∈ range N, ∑ a ∈ range m, F (i+N*a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_range_succ,Nat.add_comm i]

private theorem grid_succ (M R k : ℕ) (F : ℕ × ℕ → ℕ) :
    (∑ p ∈ grid M R (k+1), F p) = ∑ p ∈ grid M R k,
       ∑ a ∈ range M, ∑ b ∈ range M,
         F (p.1+R*M^k*a,p.2+R*M^k*b) := by
  rw [grid,grid,sum_product,sum_product,pow_succ,← mul_assoc,rectangles]
  apply sum_congr rfl
  intro i _
  simp_rw [rectangles (R*M^k) _ M]
  rw [sum_comm]

private theorem cost (M L : ℕ) (g : ℕ → ℕ → ℂ) {δ : ℝ} (hd : 0 < δ)
    (hc : (∑ a ∈ range M, ∑ b ∈ range M, ‖g a b‖^2) ≤ L*δ^2) :
    (∑ a ∈ range M, ∑ b ∈ range M, mult M δ (g a b)) ≤ (L+1)*M^2 := by
  have localCost (z : ℂ) : (mult M δ z:ℝ)*δ^2 ≤ δ^2 + (M:ℝ)^2*‖z‖^2 := by
    unfold mult
    split
    next h =>
      rw [Nat.cast_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 2) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    next => simp only [Nat.cast_one,one_mul]; exact le_add_of_nonneg_right (by positivity)
  have bound : ((∑ a ∈ range M, ∑ b ∈ range M, mult M δ (g a b)):ℝ)*δ^2 ≤
      ((L:ℝ)+1)*M^2*δ^2 := by
    simp only [sum_mul]
    calc
      _ ≤ ∑ a ∈ range M, ∑ b ∈ range M, (δ^2 + (M:ℝ)^2*‖g a b‖^2) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => localCost _
      _ = (M:ℝ)^2*δ^2 + (M:ℝ)^2*(∑ a ∈ range M, ∑ b ∈ range M, ‖g a b‖^2) := by
        simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum]
        ring
      _ ≤ (M:ℝ)^2*δ^2+(M:ℝ)^2*(L*δ^2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
      _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_right bound (sq_pos_of_pos hd)

private theorem split_coord (hM : 2 ≤ M) (hR : 0 < R) (i a k : ℕ) :
    ((i+R*M^k*a:ℕ):ℝ) / ↑(R*M^(k+1)) = ((a:ℝ)+i/↑(R*M^k))/M := by
  have hm : 0 < M := by omega
  push_cast
  rw [pow_succ]
  field_simp
  ring

private theorem split_time (hM : 2 ≤ M) (hR : 0 < R) (i a k t : ℕ) :
    (M:ℝ)^(t+1)*↑(i+R*M^k*a) / ↑(R*M^(k+1)) =
      (M:ℝ)^t*i/↑(R*M^k) + (((M:ℤ)^t*a:ℤ):ℝ) := by
  have hm : 0 < M := by omega
  rw [mul_div_assoc,split_coord hM hR,pow_succ]
  push_cast
  field_simp
  ring

theorem weight_succ (hM : 2 ≤ M) (hR : 0 < R) (f : ℝ × ℝ → ℂ)
    (hf : ∀ x y : ℝ, ∀ a b : ℤ, f (x+a,y+b)=f (x,y)) (δ : ℝ) (i j a b k : ℕ) :
    weight f δ M R (k+1) (i+R*M^k*a,j+R*M^k*b) =
    weight f δ M R k (i,j) *
      mult M δ (f (((a:ℝ)+i/↑(R*M^k))/M,((b:ℝ)+j/↑(R*M^k))/M)) := by
  simp only [weight,times,card_filter,sum_range_succ',pow_zero,one_mul,
    split_time hM hR, hf, split_coord hM hR]
  rw [pow_add]
  unfold mult
  split <;> simp_all only [pow_zero,pow_one]

theorem weighted_bound (hM : 2 ≤ M) (hR : 0 < R) (f : ℝ × ℝ → ℂ)
    (hf : ∀ x y : ℝ, ∀ a b : ℤ, f (x+a,y+b)=f (x,y)) {δ : ℝ} (hd : 0 < δ) (L : ℕ)
    (hc : ∀ x y : ℝ, ∑ a ∈ range M, ∑ b ∈ range M,
      ‖f (((a:ℝ)+x)/M,((b:ℝ)+y)/M)‖^2 ≤ L*δ^2) (k : ℕ) :
    (∑ p ∈ grid M R k, weight f δ M R k p) ≤ R^2*((L+1)*M^2)^k := by
  induction k with
  | zero => simp [weight,times,grid,pow_two]
  | succ k ih =>
    rw [grid_succ,pow_succ ((L+1)*M^2),← mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [sum_mul]
    apply sum_le_sum
    rintro ⟨i,j⟩ _
    simp only [weight_succ hM hR f hf,← mul_sum]
    exact Nat.mul_le_mul_left _ (cost M L _ hd (hc _ _))

theorem heavy (hM : 2 ≤ M) (hR : 0 < R) (f : ℝ × ℝ → ℂ)
    (hf : ∀ x y : ℝ, ∀ a b : ℤ, f (x+a,y+b)=f (x,y)) {δ : ℝ} (hd : 0 < δ) (L : ℕ)
    (hc : ∀ x y : ℝ, ∑ a ∈ range M, ∑ b ∈ range M,
      ‖f (((a:ℝ)+x)/M,((b:ℝ)+y)/M)‖^2 ≤ L*δ^2) (l : ℕ) :
    ((grid M R (4*l)).filter (good f δ M R l)).card ≤ R^2*((L+1)^4*M^2)^l := by
  have hm : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_left (c:=(M^2)^(3*l)) _ (by positivity)
  let G := grid M R (4*l)
  let H := G.filter (good f δ M R l)
  calc
    _ = ∑ _p ∈ H, (M^2)^(3*l) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ p ∈ H, weight f δ M R (4*l) p := by
      apply sum_le_sum
      intro p hp
      exact Nat.pow_le_pow_right (by positivity) (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ G, weight f δ M R (4*l) p := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := weighted_bound hM hR f hf hd L hc (4*l)
    _ = _ := by simp only [mul_pow,← pow_mul]; ring

end TMHeavyGrid
