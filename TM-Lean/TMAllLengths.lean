import TMNormal

/-!
# From dyadic lengths to all prefix lengths

The proof uses only frequencies of larger finite words. The shifted copies of
one centered cylinder test at disjoint positions have zero limiting covariance.
A bounded number of these shifts costs only boundary terms. The squared sum is
nonnegative, so its average at the next dyadic length controls any prefix.
-/
noncomputable section
namespace TMAllLengths
open Filter Topology Finset TMNormal

theorem block_lt (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (i l : ℕ) :
    block b x i l < b^l := by
  have h : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  unfold block
  rw [Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _)), Nat.cast_pow]
  exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)

theorem block_split (b : ℕ) (x : ℝ) (i l : ℕ) :
    (b:ℝ)^l * Int.fract ((b:ℝ)^i*x) =
      block b x i l + Int.fract ((b:ℝ)^(i+l)*x) := by
  let t := (b:ℝ)^i*x
  let y := (b:ℝ)^l*Int.fract t
  have e : (b:ℝ)^(i+l)*x = ↑((b:ℤ)^l * ⌊t⌋) + y := by
    push_cast
    unfold y
    rw [← mul_add,Int.floor_add_fract]
    unfold t
    rw [pow_add]
    ring
  have hp : 0 ≤ y := mul_nonneg (by positivity) (Int.fract_nonneg _)
  rw [e,Int.fract_intCast_add]
  change y = (⌊y⌋₊:ℝ) + Int.fract y
  rw [← Int.cast_natCast,Int.natCast_floor_eq_floor hp,Int.floor_add_fract]

theorem block_add (b : ℕ) (x : ℝ) (i l s : ℕ) :
    block b x i (l+s) = block b x i l * b^s + block b x (i+l) s := by
  have h : (b:ℝ)^(l+s)*Int.fract ((b:ℝ)^i*x) =
      (b:ℝ)^s*Int.fract ((b:ℝ)^(i+l)*x) + ↑(block b x i l * b^s) := by
    rw [pow_add,mul_comm ((b:ℝ)^l),mul_assoc,block_split]
    push_cast
    ring
  unfold block at *
  rw [h,Nat.floor_add_natCast (mul_nonneg (by positivity) (Int.fract_nonneg _)),Nat.add_comm]

/-- Decompose a rectangle of words into equally long consecutive rows. -/
theorem rectangle (m n : ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ range (m*n), f z) =
      ∑ i ∈ range m, ∑ j ∈ range n, f (i*n+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ _ m, ih]

def noise (f : ℕ → ℝ) (B : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | h+1, z => noise f B h (z/B) + f (z%B)

theorem variance {B : ℕ} (hB : 0 < B) (f : ℕ → ℝ)
    (hf : ∑ j ∈ range B, f j = 0)
    (h1 : ∀ j, |f j| ≤ 1) (H : ℕ) :
    (∑ z ∈ range (B^H), (noise f B H z)^2) ≤ (B:ℝ)^H * H := by
  induction H with
  | zero => simp [noise]
  | succ H ih =>
    rw [pow_succ,rectangle]
    have aux (i : ℕ) : (∑ j ∈ range B, noise f B (H+1) (i*B+j)^2) ≤
        (B:ℝ) * noise f B H i ^ 2 + B := by
      let a := noise f B H i
      calc
        _ ≤ ∑ j ∈ range B, (a^2 + 1 + (2*a)*f j) := by
          apply sum_le_sum
          intro j hj
          have h := mem_range.mp hj
          rw [noise,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h, Nat.mul_comm i B,
            Nat.mul_add_div hB,Nat.div_eq_of_lt h,Nat.add_zero]
          change (a+f j)^2 ≤ _
          have := abs_le.mp (h1 j)
          nlinarith [this.1,this.2]
        _ = _ := by
          rw [sum_add_distrib,← mul_sum,hf,sum_const,card_range,nsmul_eq_mul]
          unfold a
          ring
    apply le_trans (sum_le_sum (fun i _ => aux i))
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_succ,pow_succ]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ B)) _)
      (le_of_eq (by ring))

def test (b l r w z : ℕ) : ℝ :=
  (if z / b^r = w then (1:ℝ) else 0) - 1 / (b:ℝ)^l

theorem test_centered {b l w : ℕ} (hb : 2 ≤ b) (hw : w < b^l) (r : ℕ) :
    (∑ j ∈ range (b^(l+r)), test b l r w j) = 0 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have aux (i : ℕ) : (∑ j ∈ range (b^r), test b l r w (i*b^r+j)) =
      (b:ℝ)^r * ((if i=w then (1:ℝ) else 0) - 1 / (b:ℝ)^l) := by
    have hp : 0 < b^r := Nat.pow_pos (by omega)
    rw [← Nat.cast_pow,← card_range (b^r),← nsmul_eq_mul,← sum_const]
    simp only [card_range]
    apply sum_congr rfl
    intro j hj
    unfold test
    rw [Nat.mul_comm i, Nat.mul_add_div hp,Nat.div_eq_of_lt (mem_range.mp hj),Nat.add_zero]
  rw [pow_add,rectangle]
  simp_rw [aux]
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
  simp [hw,ne_of_gt hb']

theorem centered_le_one {b : ℕ} (hb : 2 ≤ b) (l : ℕ) (z : ℝ) (h : z=0 ∨ z=1) :
    |z - 1/(b:ℝ)^l| ≤ 1 := by
  have hB : (1:ℝ) ≤ (b:ℝ)^l := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hp : 0 < (b:ℝ)^l := by linarith
  have hv : 1/(b:ℝ)^l ≤ 1 := (div_le_one hp).mpr hB
  have hn := one_div_pos.mpr hp
  rw [abs_le]
  rcases h with rfl | rfl <;> constructor <;> linarith

theorem sample_noise {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (l r w H j : ℕ) :
    noise (test b l r w) (b^(l+r)) H (block b x j (H*(l+r))) =
    ∑ t ∈ range H, (hit b x l w (j+t*(l+r)) - 1/(b:ℝ)^l) := by
  induction H with
  | zero => simp [noise]
  | succ H ih =>
    have h := block_lt b hb x (j+H*(l+r)) (l+r)
    rw [Nat.succ_mul,block_add b x j (H*(l+r)), noise,Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt h,Nat.mul_comm (block _ _ _ _) (b^(l+r)),
      Nat.mul_add_div (Nat.pow_pos (by omega : 0 < b)),Nat.div_eq_of_lt h,
      Nat.add_zero,ih,sum_range_succ]
    congr 1
    unfold test hit
    rw [block_add b x (j+H*(l+r)),Nat.mul_comm (block _ _ _ _) (b^r),
      Nat.mul_add_div (Nat.pow_pos (by omega : 0 < b)),
      Nat.div_eq_of_lt (block_lt b hb x _ _),Nat.add_zero]

/-- A uniform upper density bound with arbitrary starting positions. -/
def Upper (b : ℕ) (x : ℝ) (σ : ℕ → ℕ) (C : ℝ) :=
  ∀ m : ℕ, ∀ᶠ N : ℕ in atTop, ∀ z < b^m,
    (∑ j ∈ range N, hit b x m z (σ j)) ≤ C * N / (b:ℝ)^m

theorem cap_sq {b : ℕ} (hb : 2 ≤ b) {x : ℝ} {σ : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : Upper b x σ C) {l w : ℕ} (hw : w < b^l) (r H : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ range N, (∑ t ∈ range H,
        (hit b x l w (σ j + t*(l+r)) - 1/(b:ℝ)^l))^2) ≤ C*N*H := by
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
  have expansion (j : ℕ) :
      (∑ t ∈ range H, (hit b x l w (σ j + t*(l+r)) - 1/(b:ℝ)^l))^2 =
      ∑ z ∈ range (b^m), (F z)^2*hit b x m z (σ j) := by
    rw [← sample_noise hb]
    simp [hit, mul_ite, mem_range.mpr (block_lt b hb x (σ j) m),F,m]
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

theorem sum_bound {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (n : ℕ) :
    |∑ i ∈ range n, f i| ≤ n := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa using sum_le_card_nsmul (range n) (fun i => |f i|) 1 (fun i _ => hf i)

theorem shifted {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (n a : ℕ) :
    |(∑ i ∈ range n, f i) - ∑ i ∈ range n, f (i+a)| ≤ 2*a := by
  have h := sum_range_add f n a
  rw [Nat.add_comm n a,sum_range_add] at h
  have eq : (∑ i ∈ range n, f i) - ∑ i ∈ range n, f (i+a) =
      (∑ i ∈ range a, f i) - ∑ i ∈ range a, f (n+i) := by
    simp_rw [Nat.add_comm _ a]
    linarith
  rw [eq,two_mul]
  exact (abs_sub _ _).trans (add_le_add (sum_bound hf a) (sum_bound (fun i => hf (n+i)) a))

theorem boundary {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (n H l : ℕ) :
    |(H:ℝ)*(∑ i ∈ range n, f i) - ∑ i ∈ range n, ∑ t ∈ range H, f (i+t*l)| ≤
      ∑ t ∈ range H, 2*((t*l:ℕ):ℝ) := by
  rw [sum_comm (s:=range n) (t:=range H)]
  have h : (H:ℝ)*(∑ i ∈ range n, f i) = ∑ _ ∈ range H, ∑ i ∈ range n, f i := by simp
  rw [h,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => shifted hf n (t*l))


theorem sq_mean_bound {g : ℕ → ℝ} {N H : ℕ} {C ε : ℝ}
    (he : 0 < ε) (hc : C < (ε/2)^2 * H)
    (hg : (∑ i ∈ range N, g i ^ 2) ≤ C*N*H) :
    |∑ i ∈ range N, g i| ≤ ε/2 * H * N := by
  have hcs : (∑ i ∈ range N, g i)^2 ≤ (N:ℝ) * (∑ i ∈ range N, g i ^ 2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) g
  have h : |∑ i ∈ range N, g i| ^ 2 ≤ (ε/2*H*N)^2 := by
    rw [sq_abs]
    calc
      _ ≤ (N:ℝ) * (C*N*H) := hcs.trans (mul_le_mul_of_nonneg_left hg (by positivity))
      _ ≤ (N:ℝ) * ((ε/2)^2*H*N*H) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.le (by positivity))
          (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq h (by positivity)

theorem via_upper {b : ℕ} (hb : 2 ≤ b) {x : ℝ} {a d : ℕ} (hd : 0 < d)
    {C : ℝ} (hC : 0 ≤ C) (h : Upper b x (fun j => a+d*j) C)
    {l w : ℕ} (hw : w < b^l) :
    Tendsto (fun N : ℕ => (∑ j ∈ range N, hit b x l w (a+d*j))/(N:ℝ)) atTop
      (𝓝 (1/(b:ℝ)^l)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨H,hh⟩ := exists_nat_gt (C/(ε/2)^2)
  have hp : (0:ℝ) < H := (div_nonneg hC (by positivity)).trans_lt hh
  have hH : C < (ε/2)^2*H := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hh
  let p := 1 / (b:ℝ)^l
  let f := fun j => hit b x l w (a+d*j) - p
  have hf (i : ℕ) : |f i| ≤ 1 := by
    apply centered_le_one hb
    unfold hit
    split <;> simp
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
  rw [Real.dist_eq,div_sub' (ne_of_gt hN),abs_div,abs_of_pos hN,div_lt_iff₀ hN]
  unfold f p at hh'
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh'
  exact hh'


theorem sampled {b : ℕ} {x : ℝ} {M N a d l w : ℕ} (hd : 0 < d) (hm : a+d*N ≤ M) :
    (∑ i ∈ range N, hit b x l w (a+d*i)) ≤ ∑ i ∈ range M, hit b x l w i := by
  apply sum_le_sum_of_injOn (fun i => a+d*i)
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hd) _) hm)
  · intro i _
    exact le_rfl
  · intro i _ _
    unfold hit
    split <;> simp

theorem dyadic_upper {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (h : Dyadic b x) :
    Upper b x (fun j => j) 4 := by
  have hb' : 0 < b := by omega
  intro m
  have hbp : 0 < (b:ℝ)^m := by positivity
  have allw : ∀ᶠ k : ℕ in atTop, ∀ w ∈ range (b^m),
      freq b x m w (2^k) < 2/(b:ℝ)^m := by
    apply (Finset.eventually_all _).mpr
    intro w hw
    exact (h m w (mem_range.mp hw)).eventually
      (gt_mem_nhds ((div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) hbp)))
  have big : Tendsto (fun N : ℕ => Nat.log 2 N + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2^k)] with N hn
    exact Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)
  filter_upwards [big.eventually allw,eventually_gt_atTop (0:ℕ)] with N hn hN
  intro w hw
  let k := Nat.log 2 N + 1
  have hM : N ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hu : ((2^k:ℕ):ℝ) ≤ 2*(N:ℝ) := by
    have hv : 2^k ≤ 2*N := by
      unfold k
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hN.ne')
    exact_mod_cast hv
  have hv : freq b x m w (2^k) < 2/(b:ℝ)^m := hn w (mem_range.mpr hw)
  unfold freq at hv
  rw [div_lt_iff₀ (by positivity)] at hv
  calc
    _ ≤ ∑ i ∈ range (2^k), hit b x m w i := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono hM) ?_
      intro i _ _
      unfold hit
      split <;> simp
    _ ≤ 2/(b:ℝ)^m*((2^k:ℕ):ℝ) := hv.le
    _ ≤ 2/(b:ℝ)^m*(2*(N:ℝ)) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

theorem upper_normal {b : ℕ} (hb : 2 ≤ b) {x : ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : Upper b x (fun j => j) C) : Normal b x := by
  intro l w hw
  have hs : Upper b x (fun j => 0+1*j) C := by simpa only [one_mul,zero_add]
  unfold freq
  simpa only [zero_add,one_mul] using via_upper hb (a:=0) (d:=1) (by decide) hC hs hw

theorem all_lengths {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (h : Dyadic b x) :
    Normal b x := upper_normal hb (by norm_num : (0:ℝ) ≤ 4) (dyadic_upper hb h)

theorem dominated {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (C : ℝ)
    (h : ∀ l w : ℕ, w < b^l → ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, freq b x l w N ≤ C/(b:ℝ)^l + δ) :
    Normal b x := by
  apply upper_normal hb (by positivity : 0 ≤ |C|+1)
  intro l
  have hb' : 0 < b := by omega
  have aux := (Finset.eventually_all (range (b^l))).mpr
    (fun w hw => h l w (mem_range.mp hw) (1/(b:ℝ)^l) (by positivity))
  filter_upwards [aux,eventually_gt_atTop (0:ℕ)] with N hn hp
  intro w hw
  have h' := hn w (mem_range.mpr hw)
  unfold freq at h'
  rw [div_le_iff₀ (by positivity)] at h'
  apply h'.trans
  rw [← add_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add_left (le_abs_self _) _) (by positivity)) (by positivity)

theorem ap {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (h : Normal b x) (a d : ℕ) (hd : 0 < d)
    {l w : ℕ} (hw : w < b^l) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, hit b x l w (a+d*i)) / (N:ℝ)) atTop
      (𝓝 (1/(b:ℝ)^l)) := by
  apply via_upper hb hd (by positivity : (0:ℝ) ≤ 4*((a:ℝ)+d)) _ hw
  have hh : Dyadic b x :=
    fun m v hv => (h m v hv).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  intro m
  have hseq : Tendsto (fun N : ℕ => a+d*N) atTop atTop :=
    tendsto_atTop_mono (fun n => le_trans (Nat.le_mul_of_pos_left n hd) (Nat.le_add_left _ a))
      tendsto_id
  filter_upwards [hseq.eventually (dyadic_upper hb hh m),eventually_gt_atTop (0:ℕ)] with N hn hp
  intro z hz
  apply le_trans (sampled hd (le_refl (a+d*N))) ((hn z hz).trans _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α:=ℝ) a)]

end TMAllLengths
