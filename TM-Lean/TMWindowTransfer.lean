import TMShapeCount
import TMWindowsNormal

/-!
A version for real observations varying with the sample length. Only
one input window per k needs to have the asserted limiting statistics.
The integral constant and the sign of the linear term can change at
each k. The number of codes stays fixed under either sign.
-/
noncomputable section
namespace TMWindowTransfer
open TMProduct TMNormal TMWindowsNormal TMCarry TMShapeCount Filter Topology Finset
variable {b : ℕ}

theorem signed (hb : 2 ≤ b) (ε : ℕ → ℕ → Bool) (x z : ℕ → ℝ)
    (M : ℕ → ℕ) (ht : Tendsto M atTop atTop) (A B D : ℤ) (C : ℕ → ℤ)
    (s : ℕ → ℤ) (hs : ∀ k, |s k| = 1) (ha : A ≠ 0)
    (h : ∀ k, (D:ℝ)*z k = A*x k + (B*s k:ℤ)*τ b (ε k) + C k)
    (hx : Regular b x M) : Regular b z M := by
  apply dominated hb ht (4*(codes A B D).card)
  intro l w _
  let L := 2^l
  have hL : 0 < L := by unfold L; positivity
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hh : 1/(b:ℝ)^l < 2/(b:ℝ)^l :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hv : ∀ᶠ k : ℕ in atTop, ∀ r ∈ range L, ∀ v ∈ range (b^l),
      (∑ i ∈ range (M k/L+1), hit b (x k) l v (r+L*i)) / ((M k/L+1:ℕ):ℝ) ≤ 2/(b:ℝ)^l := by
    apply (eventually_all_finset _).mpr
    intro r _
    apply (eventually_all_finset _).mpr
    intro v hV
    exact ((ap hb ht hx r L hL (mem_range.mp hV)).eventually (gt_mem_nhds hh)).mono
      (fun _ hk => hk.le)
  filter_upwards [hv,ht.eventually (eventually_ge_atTop L)] with k hk hmk
  have same : codes A (B*s k) D = codes A B D := by
    simp only [codes,mask,TMCarry.radius,abs_mul,hs k,mul_one]
  rw [← same,show 4*↑(codes A (B*s k) D).card/(b:ℝ)^l =
    2*((codes A (B*s k) D).card*(2/(b:ℝ)^l)) by ring]
  apply finite_bound hL hmk (hit b (z k) l w) (positive _ _ _ _) (by positivity)
  intro r hr
  exact code_finite hb (ε k) ha (h k) l w r _ (mem_range.mp hr) (hk r hr)

theorem affine (hb : 2 ≤ b) (ε : ℕ → ℕ → Bool) (x z : ℕ → ℝ)
    (M : ℕ → ℕ) (ht : Tendsto M atTop atTop) (A B D : ℤ) (C : ℕ → ℤ)
    (ha : A ≠ 0) (h : ∀ k, (D:ℝ)*z k = A*x k + B*τ b (ε k) + C k)
    (hx : Regular b x M) : Regular b z M :=
  signed hb ε x z M ht A B D C (fun _ => 1) (by simp) ha (by simpa using h) hx

end TMWindowTransfer
