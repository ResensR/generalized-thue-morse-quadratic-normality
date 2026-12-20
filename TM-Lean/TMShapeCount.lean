import TMCarry

/-!
In each residue class the list of input words has uniformly bounded size.
This permits a constant-factor frequency bound with no concentration
estimates and no dependence of the constant on word length.
-/
noncomputable section
namespace TMShapeCount
open TMProduct TMNormal TMCarry Filter Topology Finset

private theorem rectangle (m n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (m*n), f j) = ∑ r ∈ range n, ∑ i ∈ range m, f (r+n*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_range_succ,Nat.mul_comm n m,Nat.add_comm i]

theorem finite_bound {L N : ℕ} (hL : 0 < L) (hN : L ≤ N)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ r ∈ range L,
      (∑ i ∈ range (N/L+1), f (r+L*i)) / ((N/L+1:ℕ):ℝ) ≤ C) :
    (∑ j ∈ range N, f j) / (N:ℝ) ≤ 2*C := by
  let m := N/L+1
  have hm' : N ≤ m*L := by rw [Nat.mul_comm]; exact le_of_lt (Nat.lt_mul_div_succ N hL)
  have hmp : 0 < (m:ℝ) := by unfold m; positivity
  have hnp : 0 < (N:ℝ) := by exact_mod_cast hL.trans_le hN
  apply (div_le_iff₀ hnp).mpr
  calc
    _ ≤ ∑ j ∈ range (m*L), f j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hm') (fun j _ _ => hf j)
    _ = _ := rectangle m L f
    _ ≤ ∑ _r ∈ range L, C*m :=
      sum_le_sum (fun r hr => (div_le_iff₀ hmp).mp (h r hr))
    _ = C*↑(m*L) := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]; ring
    _ ≤ C*↑(2*N) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact_mod_cast (show m*L ≤ 2*N by
        rw [show m=N/L+1 by rfl,Nat.succ_mul]
        have := Nat.div_mul_le_self N L
        omega)
    _ = _ := by push_cast; ring

theorem family_bound {L : ℕ} (hL : 0 < L) (f : ℕ → ℕ → ℝ) (hf : ∀ a j, 0 ≤ f a j)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ r < L, ∀ᶠ N : ℕ in atTop, ∀ a, (∑ i ∈ range N, f a (r+L*i)) / (N:ℝ) ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ a, (∑ j ∈ range N, f a j) / (N:ℝ) ≤ 2*C := by
  have hu : ∀ᶠ M : ℕ in atTop, ∀ r ∈ range L, ∀ a, (∑ i ∈ range M, f a (r+L*i)) / (M:ℝ) ≤ C :=
    (eventually_all_finset _).mpr (fun r hr => h r (mem_range.mp hr))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hu
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (M*L)] with N hN hN'
  intro a
  let m := N/L+1
  have hm : M ≤ m := Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hL).mpr hN')
  exact finite_bound hL hN (f a) (hf a) hc (fun r hr => hM m hm r hr a)

def FamilyAP (b : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ r L : ℕ, 0 < L → ∀ l w : ℕ, w < b^l →
  ∀ᶠ N : ℕ in atTop, ∀ a,
    (∑ i ∈ range N, hit b (x a) l w (r+L*i)) / (N:ℝ) ≤ 2/(b:ℝ)^l

theorem positive (b : ℕ) (x : ℝ) (l w j : ℕ) : 0 ≤ hit b x l w j := by
  unfold hit
  split <;> norm_num

theorem code_finite {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool)
    {A B C D : ℤ} {x z : ℝ} (ha : A ≠ 0) (h : (D:ℝ)*z = A*x + B*τ b ε + C)
    (l w r N : ℕ) (hr : r < 2^l)
    (hn : ∀ v ∈ range (b^l), (∑ i ∈ range N, hit b x l v (r+2^l*i)) / (N:ℝ) ≤ 2/(b:ℝ)^l) :
    (∑ i ∈ range N, hit b z l w (r+2^l*i)) / (N:ℝ) ≤
      (codes A B D).card*(2/(b:ℝ)^l) := by
  let L := 2^l
  have hl : l ≤ 2^l := Nat.lt_two_pow_self.le
  let W := fun m => decode b ε A B D l r l w m % b^l
  have pos : 0 < b^l := Nat.pow_pos (by omega)
  have pointwise (i : ℕ) : hit b z l w (r+L*i) ≤
      ∑ m ∈ codes A B D, hit b x l (W m) (r+L*i) := by
    by_cases he : block b z (r+L*i) l = w
    · obtain ⟨m,hm,he'⟩ := recover hb ε ha h hr hl i
      rw [show block b z (r+2^l*i) l = w from he] at he'
      have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      have hu : block b x (r+2^l*i) l < b^l := by
        unfold block
        rw [Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _)), Nat.cast_pow]
        exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)
      have hv : block b x (r+L*i) l = W m := by
        unfold W
        rw [← he',Nat.mod_eq_of_lt hu]
      apply le_trans _ (single_le_sum (fun m _ => positive b x l (W m) (r+L*i)) hm)
      simp [hit,he,hv]
    · rw [hit,ite_eq_right he]
      exact sum_nonneg (fun m _ => positive _ _ _ _ _)
  have le := div_le_div_of_nonneg_right (sum_le_sum (s:=range N) (fun i _ => pointwise i))
    (by positivity : (0:ℝ) ≤ N)
  refine le.trans ?_
  rw [sum_comm,sum_div]
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=codes A B D) (fun m _ => hn (W m) (mem_range.mpr (Nat.mod_lt _ pos)))

theorem code_family {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → ℕ → Bool) {A B C D : ℤ} {x z : ℕ → ℝ}
    (ha : A ≠ 0) (h : ∀ a, (D:ℝ)*z a = A*x a + B*τ b (ε a) + C)
    (hx : FamilyAP b x) (l w : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ a, freq b (z a) l w N ≤ 4*(codes A B D).card/(b:ℝ)^l := by
  let L := 2^l
  have hL : 0 < L := by unfold L; positivity
  rw [show 4*↑(codes A B D).card/(b:ℝ)^l =
    2*((codes A B D).card*(2/(b:ℝ)^l)) by ring]
  apply family_bound hL (fun a => hit b (z a) l w) (fun a => positive _ _ _ _) (by positivity)
  intro r hr
  have bound : ∀ᶠ N : ℕ in atTop, ∀ v ∈ range (b^l), ∀ a,
      (∑ i ∈ range N, hit b (x a) l v (r+L*i)) / (N:ℝ) ≤ 2/(b:ℝ)^l :=
    (eventually_all_finset _).mpr fun v hv => hx r L hL l v (mem_range.mp hv)
  filter_upwards [bound] with N hn
  intro a
  exact code_finite hb (ε a) ha (h a) l w r N hr (fun v hv => hn v hv a)

def APBound (b : ℕ) (x : ℝ) : Prop :=
  ∀ r L : ℕ, 0 < L → ∀ l w : ℕ, w < b^l →
  ∀ᶠ N : ℕ in atTop,
    (∑ i ∈ range N, hit b x l w (r+L*i)) / (N:ℝ) ≤ 2/(b:ℝ)^l

theorem code_count {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) {A B C D : ℤ} {x z : ℝ}
    (ha : A ≠ 0) (h : (D:ℝ)*z = A*x + B*τ b ε + C)
    (hx : APBound b x) (l w : ℕ) :
    ∀ᶠ N : ℕ in atTop, freq b z l w N ≤ 4*(codes A B D).card/(b:ℝ)^l := by
  have hf : FamilyAP b (fun _ => x) := by
    intro r L hL v y hy
    filter_upwards [hx r L hL v y hy] with N hn
    exact fun _ => hn
  filter_upwards [code_family hb (fun _ => ε) (x:=fun _ => x) (z:=fun _ => z)
    ha (fun _ => h) hf l w] with N hn
  exact hn 0

end TMShapeCount
