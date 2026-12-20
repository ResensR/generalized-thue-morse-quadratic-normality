import TMAllLengths
import TMVaryNormal

/-! Uniform-in-family version of the disjoint-block variance argument.
All test lengths and boundary costs are chosen independently of the family index. -/
noncomputable section
namespace TMVaryLengths
open Filter Topology Finset
open TMNormal (freq hit block)
open TMVaryNormal
open TMAllLengths (noise test variance centered_le_one test_centered sample_noise
  block_lt sq_mean_bound boundary sampled)

/-- A uniform upper density bound with arbitrary starting positions. -/
def Upper (b : ℕ) (x : ℕ → ℝ) (σ : ℕ → ℕ) (C : ℝ) :=
  ∀ m : ℕ, ∀ᶠ N : ℕ in atTop, ∀ i, ∀ z < b^m,
    (∑ j ∈ range N, hit b (x i) m z (σ j)) ≤ C * N / (b:ℝ)^m

theorem cap_sq {b : ℕ} (hb : 2 ≤ b) {x : ℕ → ℝ} {σ : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : Upper b x σ C) {l w : ℕ} (hw : w < b^l) (r H : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i,
      (∑ j ∈ range N, (∑ t ∈ range H,
        (hit b (x i) l w (σ j + t*(l+r)) - 1/(b:ℝ)^l))^2) ≤ C*N*H := by
  let m := H*(l+r)
  let F := noise (test b l r w) (b^(l+r)) H
  have hb' : 0 < b := by omega
  have hp : (0:ℝ) < (b:ℝ)^m := by positivity
  have bound : (∑ z ∈ range (b^m), (F z)^2) ≤ (b:ℝ)^m * H := by
    have ht (j : ℕ) : |test b l r w j| ≤ 1 := by
      apply centered_le_one hb
      split <;> simp
    have hv := variance (Nat.pow_pos hb') _ (test_centered hb hw r) ht H
    simpa only [Nat.cast_pow,← pow_mul,Nat.mul_comm (l+r)] using hv
  filter_upwards [h m] with N hn
  intro i
  specialize hn i
  have expansion (j : ℕ) :
      (∑ t ∈ range H, (hit b (x i) l w (σ j + t*(l+r)) - 1/(b:ℝ)^l))^2 =
      ∑ z ∈ range (b^m), (F z)^2*hit b (x i) m z (σ j) := by
    rw [← sample_noise hb]
    simp [hit, mul_ite, mem_range.mpr (block_lt b hb (x i) (σ j) m),F,m]
  simp_rw [expansion]
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ range (b^m), (F z)^2 * (C*N/(b:ℝ)^m) := by
      apply sum_le_sum
      intro z hz
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hn z (mem_range.mp hz)) (sq_nonneg _)
    _ ≤ (b:ℝ)^m * H * (C*N/(b:ℝ)^m) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by field_simp

theorem via_upper {b : ℕ} (hb : 2 ≤ b) {x : ℕ → ℝ} {a d : ℕ} (hd : 0 < d)
    {C : ℝ} (hC : 0 ≤ C) (h : Upper b x (fun j => a+d*j) C)
    {l w : ℕ} (hw : w < b^l) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ i,
      |(∑ j ∈ range N, hit b (x i) l w (a+d*j))/(N:ℝ) - 1/(b:ℝ)^l| < δ := by
  intro ε he
  obtain ⟨H,hh⟩ := exists_nat_gt (C/(ε/2)^2)
  have hp : (0:ℝ) < H := (div_nonneg hC (by positivity)).trans_lt hh
  have hH : C < (ε/2)^2*H := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hh
  let p := 1 / (b:ℝ)^l
  let K := ∑ t ∈ range H, 2*((t*l:ℕ):ℝ)
  have ha : ∀ᶠ N : ℕ in atTop, K < ε/2*H*N := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop (K/(ε/2*H)))] with N hn
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hn
  let r := (d-1)*l
  have hs := cap_sq hb hC h hw r H
  have heq (j t : ℕ) : a+d*j+t*(l+r) = a+d*(j+t*l) := by
    have hd' : l+r = d*l := by unfold r; rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left l hd; omega
    rw [hd']
    ring
  filter_upwards [ha,hs,eventually_gt_atTop (0:ℕ)] with N hn hsq hn'
  intro i
  specialize hsq i
  let f := fun j => hit b (x i) l w (a+d*j) - p
  have hf (i : ℕ) : |f i| ≤ 1 := by
    apply centered_le_one hb
    unfold hit
    split <;> simp
  simp only [heq] at hsq
  have ha' : |∑ j ∈ range N, ∑ t ∈ range H, f (j+t*l)| ≤ ε/2*H*N :=
    sq_mean_bound he hH hsq
  have hm := boundary hf N H l
  have hfin : |(H:ℝ)*(∑ i ∈ range N, f i)| < ε/2*H*N + ε/2*H*N :=
    by
      have triangle (a b : ℝ) : |a| ≤ |a-b|+|b| := by simpa only [sub_zero] using abs_sub_le a b 0
      exact lt_of_le_of_lt (triangle _ _) (add_lt_add_of_lt_of_le (hm.trans_lt hn) ha')
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn'
  have hh' : |∑ i ∈ range N, f i| < ε*N := by
    rw [abs_mul,abs_of_pos hp] at hfin
    apply lt_of_mul_lt_mul_left _ hp.le
    convert hfin using 1
    ring
  rw [div_sub' (ne_of_gt hN),abs_div,abs_of_pos hN,div_lt_iff₀ hN]
  unfold f p at hh'
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh'
  exact hh'


theorem dyadic_upper {b : ℕ} (hb : 2 ≤ b) {x : ℕ → ℝ} (h : Dyadic b x) :
    Upper b x (fun j => j) 4 := by
  have hb' : 0 < b := by omega
  intro m
  have hbp : 0 < (b:ℝ)^m := by positivity
  have allw : ∀ᶠ k : ℕ in atTop, ∀ w ∈ range (b^m), ∀ i,
      freq b (x i) m w (2^k) < 2/(b:ℝ)^m := by
    apply (Finset.eventually_all _).mpr
    intro w hw
    filter_upwards [h m w (mem_range.mp hw) (1/(b:ℝ)^m) (by positivity)] with k hk
    intro i
    have hx := (abs_lt.mp (hk i)).2
    apply (sub_lt_iff_lt_add.mp hx).trans_le
    rw [← add_div]; norm_num
  have big : Tendsto (fun N : ℕ => Nat.log 2 N + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2^k)] with N hn
    exact Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)
  filter_upwards [big.eventually allw,eventually_gt_atTop (0:ℕ)] with N hn hN
  intro i w hw
  let k := Nat.log 2 N + 1
  have hM : N ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hu : ((2^k:ℕ):ℝ) ≤ 2*(N:ℝ) := by
    have hv : 2^k ≤ 2*N := by
      unfold k
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hN.ne')
    exact_mod_cast hv
  have hv : freq b (x i) m w (2^k) < 2/(b:ℝ)^m := hn w (mem_range.mpr hw) i
  unfold freq at hv
  rw [div_lt_iff₀ (by positivity)] at hv
  calc
    _ ≤ ∑ j ∈ range (2^k), hit b (x i) m w j := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono hM) ?_
      intro i _ _
      unfold hit
      split <;> simp
    _ ≤ 2/(b:ℝ)^m*((2^k:ℕ):ℝ) := hv.le
    _ ≤ 2/(b:ℝ)^m*(2*(N:ℝ)) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

theorem upper_normal {b : ℕ} (hb : 2 ≤ b) {x : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : Upper b x (fun j => j) C) : Normal b x := by
  intro l w hw
  have hs : Upper b x (fun j => 0+1*j) C := by simpa only [one_mul,zero_add]
  unfold freq
  simpa only [zero_add,one_mul] using via_upper hb (a:=0) (d:=1) (by decide) hC hs hw

theorem all_lengths {b : ℕ} (hb : 2 ≤ b) {x : ℕ → ℝ} (h : Dyadic b x) :
    Normal b x := upper_normal hb (by norm_num : (0:ℝ) ≤ 4) (dyadic_upper hb h)


theorem dominated {b : ℕ} (hb : 2 ≤ b) {x : ℕ → ℝ} (C : ℝ)
    (h : ∀ l w : ℕ, w < b^l → ∀ᶠ N in atTop, ∀ i, freq b (x i) l w N ≤ C/(b:ℝ)^l) :
    Normal b x := by
  apply upper_normal hb (abs_nonneg C)
  intro l
  have aux := (Finset.eventually_all (range (b^l))).mpr
    (fun w hw => h l w (mem_range.mp hw))
  filter_upwards [aux,eventually_gt_atTop (0:ℕ)] with N hn hp
  intro i w hw
  have h' := hn w (mem_range.mpr hw) i
  unfold freq at h'
  rw [div_le_iff₀ (by positivity)] at h'
  apply h'.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_abs_self _) (by positivity)) (by positivity)

theorem ap {b : ℕ} (hb : 2 ≤ b) {x : ℕ → ℝ} (h : Normal b x) (a d : ℕ) (hd : 0 < d)
    {l w : ℕ} (hw : w < b^l) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ i,
      |(∑ j ∈ range N, hit b (x i) l w (a+d*j)) / (N:ℝ) - 1/(b:ℝ)^l| < δ := by
  apply via_upper hb hd (by positivity : (0:ℝ) ≤ 4*((a:ℝ)+d)) _ hw
  have hh : Dyadic b x :=
    fun m v hv δ hd' => (tendsto_pow_atTop_atTop_of_one_lt
      (by decide : 1 < (2:ℕ))).eventually (h m v hv δ hd')
  intro m
  have hseq : Tendsto (fun N : ℕ => a+d*N) atTop atTop :=
    tendsto_atTop_mono (fun n => le_trans (Nat.le_mul_of_pos_left n hd) (Nat.le_add_left _ a))
      tendsto_id
  filter_upwards [hseq.eventually (dyadic_upper hb hh m),eventually_gt_atTop (0:ℕ)] with N hn hp
  intro i z hz
  apply le_trans (sampled hd (le_refl (a+d*N))) ((hn i z hz).trans _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α:=ℝ) a)]

end TMVaryLengths
