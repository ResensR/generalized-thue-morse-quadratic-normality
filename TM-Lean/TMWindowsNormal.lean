import TMAllLengths

/-!
# Digit frequencies in a sequence of finite windows

The real representative x k can change at every sample length M k. The only
asymptotic hypothesis on lengths is M k → ∞. The H disjoint tests used at a
given tolerance are independent of k and of the representative.
-/
noncomputable section
namespace TMWindowsNormal
open Filter Topology Finset
open TMNormal (freq hit block)
open TMAllLengths (noise test variance centered_le_one test_centered sample_noise
  block_lt sq_mean_bound boundary sampled)

def Regular (b : ℕ) (x : ℕ → ℝ) (M : ℕ → ℕ) : Prop :=
  ∀ l w : ℕ, w < b^l →
    Tendsto (fun k => freq b (x k) l w (M k)) atTop (𝓝 (1/(b:ℝ)^l))

def Upper (b : ℕ) (x : ℕ → ℝ) (M : ℕ → ℕ) (σ : ℕ → ℕ) (C : ℝ) :=
  ∀ m : ℕ, ∀ᶠ k : ℕ in atTop, ∀ z < b^m,
    (∑ j ∈ range (M k), hit b (x k) m z (σ j)) ≤ C * M k / (b:ℝ)^m

variable {b : ℕ} {x : ℕ → ℝ} {M N : ℕ → ℕ}

theorem cap_sq (hb : 2 ≤ b) {σ : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : Upper b x M σ C) {l w : ℕ} (hw : w < b^l) (r H : ℕ) :
    ∀ᶠ i : ℕ in atTop,
      (∑ j ∈ range (M i), (∑ t ∈ range H,
        (hit b (x i) l w (σ j + t*(l+r)) - 1/(b:ℝ)^l))^2) ≤ C*(M i)*H := by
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
  filter_upwards [h m] with i hn
  have expansion (j : ℕ) :
      (∑ t ∈ range H, (hit b (x i) l w (σ j + t*(l+r)) - 1/(b:ℝ)^l))^2 =
      ∑ z ∈ range (b^m), (F z)^2*hit b (x i) m z (σ j) := by
    rw [← sample_noise hb]
    simp [hit, mul_ite, mem_range.mpr (block_lt b hb (x i) (σ j) m),F,m]
  simp_rw [expansion]
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ range (b^m), (F z)^2 * (C*(M i)/(b:ℝ)^m) := by
      apply sum_le_sum
      intro z hz
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hn z (mem_range.mp hz)) (sq_nonneg _)
    _ ≤ (b:ℝ)^m * H * (C*(M i)/(b:ℝ)^m) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by field_simp

theorem via_upper (hb : 2 ≤ b) (hM : Tendsto M atTop atTop) {a d : ℕ} (hd : 0 < d)
    {C : ℝ} (hC : 0 ≤ C) (h : Upper b x M (fun j => a+d*j) C)
    {l w : ℕ} (hw : w < b^l) :
    Tendsto (fun k => (∑ j ∈ range (M k), hit b (x k) l w (a+d*j))/(M k:ℝ)) atTop
      (𝓝 (1/(b:ℝ)^l)) := by
  apply Metric.tendsto_nhds.mpr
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
  filter_upwards [hM.eventually ha,hs,hM.eventually (eventually_gt_atTop (0:ℕ))] with i hn hsq hn'
  let f := fun j => hit b (x i) l w (a+d*j) - p
  have hf (i : ℕ) : |f i| ≤ 1 := by
    apply centered_le_one hb
    unfold hit
    split <;> simp
  simp only [heq] at hsq
  have ha' : |∑ j ∈ range (M i), ∑ t ∈ range H, f (j+t*l)| ≤ ε/2*H*(M i) :=
    sq_mean_bound he hH hsq
  have hm := boundary hf (M i) H l
  have hfin : |(H:ℝ)*(∑ n ∈ range (M i), f n)| < ε/2*H*(M i) + ε/2*H*(M i) :=
    by
      have triangle (a b : ℝ) : |a| ≤ |a-b|+|b| := by simpa only [sub_zero] using abs_sub_le a b 0
      exact lt_of_le_of_lt (triangle _ _) (add_lt_add_of_lt_of_le (hm.trans_lt hn) ha')
  have hN : 0 < ((M i):ℝ) := by exact_mod_cast hn'
  have hh' : |∑ n ∈ range (M i), f n| < ε*(M i) := by
    rw [abs_mul,abs_of_pos hp] at hfin
    apply lt_of_mul_lt_mul_left _ hp.le
    convert hfin using 1
    ring
  rw [Real.dist_eq,div_sub' (ne_of_gt hN),abs_div,abs_of_pos hN,div_lt_iff₀ hN]
  unfold f p at hh'
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh'
  exact hh'


theorem dominated (hb : 2 ≤ b) (hM : Tendsto M atTop atTop) (C : ℝ)
    (h : ∀ l w : ℕ, w < b^l → ∀ᶠ k in atTop, freq b (x k) l w (M k) ≤ C/(b:ℝ)^l) :
    Regular b x M := by
  have hu : Upper b x M (fun j => 0+1*j) |C| := by
    intro l
    have aux := (Finset.eventually_all (range (b^l))).mpr
      (fun w hw => h l w (mem_range.mp hw))
    filter_upwards [aux,hM.eventually (eventually_gt_atTop (0:ℕ))] with k hn hp
    intro w hw
    have h' := hn w (mem_range.mpr hw)
    unfold freq at h'
    rw [div_le_iff₀ (by positivity)] at h'
    simp only [one_mul,zero_add]
    apply h'.trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self _) (by positivity)) (by positivity)
  intro l w hw
  simpa only [freq,zero_add,one_mul] using
    via_upper hb hM (a:=0) (d:=1) (by decide) (abs_nonneg C) hu hw

theorem upper_of_regular (hb : 2 ≤ b) (hM : Tendsto M atTop atTop) (h : Regular b x M) :
    Upper b x M (fun j => j) 2 := by
  intro l
  have hp : 0 < b := by omega
  have aux : ∀ᶠ k in atTop, ∀ w ∈ range (b^l), freq b (x k) l w (M k) < 2/(b:ℝ)^l := by
    apply (Finset.eventually_all _).mpr
    intro w hw
    exact (h l w (mem_range.mp hw)).eventually
      (gt_mem_nhds (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) (by positivity)))
  filter_upwards [aux,hM.eventually (eventually_gt_atTop (0:ℕ))] with k hn hk
  intro w hw
  have h' := hn w (mem_range.mpr hw)
  unfold freq at h'
  rw [div_lt_iff₀ (by positivity),div_mul_eq_mul_div] at h'
  exact h'.le


/-- A positive-density arithmetic subsample may extend a bounded number of
positions past the right endpoint. -/
theorem progression (hb : 2 ≤ b) (hM : Tendsto M atTop atTop) (h : Regular b x M)
    (a d : ℕ) (hd : 0 < d) (R Δ : ℕ)
    (hN : ∀ᶠ k in atTop, M k ≤ R*N k ∧ a+d*N k ≤ M k+Δ)
    {l w : ℕ} (hw : w < b^l) :
    Tendsto (fun k => (∑ j ∈ range (N k), hit b (x k) l w (a+d*j))/(N k:ℝ)) atTop
      (𝓝 (1/(b:ℝ)^l)) := by
  have hlim : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro A
    filter_upwards [hM.eventually (eventually_gt_atTop (R*A)),hN] with k hk hn
    exact le_of_not_gt (fun hlt => hk.not_ge (hn.1.trans (Nat.mul_le_mul_left R hlt.le)))
  apply via_upper hb hlim hd (by positivity : (0:ℝ) ≤ 3*(R:ℝ)) _ hw
  intro m
  have hp : 0 < b := by omega
  filter_upwards [upper_of_regular hb hM h m, hN,
    hM.eventually (eventually_ge_atTop (Δ*b^m))] with k hk hn hlarge
  intro z hz
  have hadd : (∑ i ∈ range Δ, hit b (x k) m z (M k+i)) ≤ Δ := by
    have hd1 (i : ℕ) : hit b (x k) m z (M k+i) ≤ 1 := by unfold hit; split <;> simp
    simpa using sum_le_card_nsmul (range Δ) (fun i => hit b (x k) m z (M k+i)) 1
      (fun i _ => hd1 i)
  have hbig : (Δ:ℝ) ≤ (M k:ℝ)/(b:ℝ)^m :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hlarge)
  have hr : (M k:ℝ) ≤ (R:ℝ)*N k := by exact_mod_cast hn.1
  apply le_trans (sampled hd hn.2)
  rw [sum_range_add]
  apply le_trans (add_le_add (hk z hz) (hadd.trans hbig))
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem ap (hb : 2 ≤ b) (hM : Tendsto M atTop atTop) (h : Regular b x M)
    (a d : ℕ) (hd : 0 < d) {l w : ℕ} (hw : w < b^l) :
    Tendsto (fun k => (∑ j ∈ range (M k / d + 1), hit b (x k) l w (a+d*j)) /
      ((M k / d + 1:ℕ):ℝ)) atTop (𝓝 (1/(b:ℝ)^l)) := by
  apply progression hb hM h a d hd d (a+d) _ hw
  filter_upwards with k
  refine ⟨(Nat.lt_mul_div_succ (M k) hd).le,?_⟩
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d (M k / d)]
  have := Nat.div_mul_le_self (M k) d
  omega

theorem ap_floor (hb : 2 ≤ b) (hM : Tendsto M atTop atTop) (h : Regular b x M)
    (a d : ℕ) (hd : 0 < d) {l w : ℕ} (hw : w < b^l) :
    Tendsto (fun k => (∑ j ∈ range (M k / d), hit b (x k) l w (a+d*j)) /
      ((M k / d:ℕ):ℝ)) atTop (𝓝 (1/(b:ℝ)^l)) := by
  apply progression hb hM h a d hd (2*d) a _ hw
  filter_upwards [hM.eventually (eventually_ge_atTop d)] with k hk
  have hh : 1 ≤ M k / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hk)
  constructor
  · have h1 := Nat.lt_mul_div_succ (M k) hd
    apply le_trans h1.le
    rw [show 2*d*(M k/d) = d*(2*(M k/d)) by ring]
    exact Nat.mul_le_mul_left d (by omega)
  · rw [Nat.mul_comm d,Nat.add_comm]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem shift_hit (b : ℕ) (x : ℝ) (l w i j : ℕ) :
    hit b ((b:ℝ)^i*x) l w j = hit b x l w (i+j) := by
  unfold hit block
  rw [show (b:ℝ)^(i+j)*x = (b:ℝ)^j*((b:ℝ)^i*x) by rw [pow_add]; ring]

theorem suffix (hb : 2 ≤ b) (hM : Tendsto M atTop atTop) (h : Regular b x M)
    (hsub : ∀ᶠ k in atTop, N k ≤ M k ∧ M k / 2 ≤ N k) :
    Regular b (fun k => (b:ℝ)^(M k-N k)*x k) N := by
  have hlim : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro A
    filter_upwards [hM.eventually (eventually_ge_atTop (2*A)),hsub] with k hk hn
    omega
  apply dominated hb hlim 6
  intro l w hw
  filter_upwards [upper_of_regular hb hM h l,hsub,
    hlim.eventually (eventually_gt_atTop (0:ℕ))] with k hk hn hp
  unfold freq
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div]
  simp only [shift_hit]
  have hsample := sampled (b:=b) (x:=x k) (l:=l) (w:=w) (a:=M k-N k) (N:=N k)
    (d:=1) (by decide) (M:=M k) (by omega)
  simp only [one_mul] at hsample
  apply le_trans hsample ((hk w hw).trans _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 2*M k ≤ 6*N k by omega)

/-- A perturbation at the scale of one entire window leaves a bounded
number of candidates for every word ending inside the window. -/
def code (b l w : ℕ) (u : ℤ) : ℕ := ((w+u) % (b:ℤ)^l).toNat % b^l

theorem recover (hb : 2 ≤ b) {u v C : ℝ} {A J j l : ℕ} (hA : C + 1 < A)
    (h : |u-v| ≤ C/(b:ℝ)^J) (hj : j+l ≤ J) :
    ∃ n ∈ Icc (-(A:ℤ)) (A:ℤ), block b u j l = code b l (block b v j l) n := by
  let n := (block b u j l:ℤ) - block b v j l +
    (b:ℤ)^l*(⌊(b:ℝ)^j*u⌋ - ⌊(b:ℝ)^j*v⌋)
  have hbp : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hp : 0 < (b:ℝ) := by linarith
  have hd : |(b:ℝ)^(j+l)*(u-v)| ≤ C := by
    rw [abs_mul,abs_of_pos (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbp hj) (abs_nonneg _))
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h
  have hsplit (x : ℝ) :
      (b:ℝ)^l * ⌊(b:ℝ)^j*x⌋ + block b x j l + Int.fract ((b:ℝ)^(j+l)*x) =
        (b:ℝ)^(j+l)*x := by
    rw [add_assoc,← TMAllLengths.block_split,← mul_add,Int.floor_add_fract,pow_add]
    ring
  have hn : (n:ℝ) = (b:ℝ)^(j+l)*(u-v) - Int.fract ((b:ℝ)^(j+l)*u) +
      Int.fract ((b:ℝ)^(j+l)*v) := by
    unfold n
    push_cast
    rw [mul_sub,mul_sub]
    linarith [hsplit u, hsplit v]
  have hnn : -(A:ℝ) ≤ n ∧ (n:ℝ) ≤ A := by
    rw [hn]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hd
    have := Int.fract_lt_one ((b:ℝ)^(j+l)*u)
    have := Int.fract_nonneg ((b:ℝ)^(j+l)*u)
    have := Int.fract_lt_one ((b:ℝ)^(j+l)*v)
    have := Int.fract_nonneg ((b:ℝ)^(j+l)*v)
    constructor <;> linarith
  refine ⟨n,mem_Icc.mpr (by exact_mod_cast hnn),?_⟩
  have he : (block b v j l:ℤ)+n = block b u j l +
      (b:ℤ)^l*(⌊(b:ℝ)^j*u⌋ - ⌊(b:ℝ)^j*v⌋) := by unfold n; ring
  have hh := block_lt b hb u j l
  rw [code,he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hh),
    Int.toNat_natCast,Nat.mod_eq_of_lt hh]

theorem perturb (hb : 2 ≤ b) (hM : Tendsto M atTop atTop) (h : Regular b x M)
    {y : ℕ → ℝ} {C : ℝ} (hp : ∀ k, |x k - y k| ≤ C/(b:ℝ)^(M k)) :
    Regular b y M := by
  obtain ⟨A,hA⟩ := exists_nat_gt (C+1)
  let S := Icc (-(A:ℤ)) (A:ℤ)
  apply dominated hb hM (2*S.card+1)
  intro l w _
  have hp' : 0 < b := by omega
  filter_upwards [upper_of_regular hb hM h l,hM.eventually (eventually_ge_atTop (l*b^l)),
    hM.eventually (eventually_gt_atTop (0:ℕ))] with k hk hK hN
  have hl : l ≤ M k := le_trans (Nat.le_mul_of_pos_right l (Nat.pow_pos hp')) hK
  have test_pos (j z : ℕ) : 0 ≤ hit b (x k) l z j := by unfold hit; split <;> simp
  have pt (j : ℕ) (hj : j ∈ range (M k-l)) :
      hit b (y k) l w j ≤ ∑ u ∈ S, hit b (x k) l (code b l w u) j := by
    by_cases hw : block b (y k) j l = w
    · have := mem_range.mp hj
      obtain ⟨u,hu,he⟩ := recover (l:=l) (j:=j) hb hA (hp k) (by omega)
      rw [hw] at he
      apply le_trans _ (single_le_sum (f:=fun z => hit b (x k) l (code b l w z) j)
        (fun u _ => test_pos j _) hu)
      simp [hit,he,hw]
    · simp only [hit,ite_eq_right hw]
      exact sum_nonneg (fun u _ => test_pos j _)
  have left : (∑ j ∈ range (M k-l), hit b (y k) l w j) ≤
      (S.card:ℝ)*(2*M k/(b:ℝ)^l) := by
    apply le_trans (sum_le_sum pt)
    rw [sum_comm]
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro u _
    apply le_trans _ (hk (code b l w u) (Nat.mod_lt _ (Nat.pow_pos hp')))
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      (fun j _ _ => test_pos j _)
  have right : (∑ i ∈ range l, hit b (y k) l w (M k-l+i)) ≤ l := by
    have h1 (i : ℕ) : hit b (y k) l w (M k-l+i) ≤ 1 := by unfold hit; split <;> simp
    simpa using sum_le_card_nsmul (range l) (fun i => hit b (y k) l w (M k-l+i)) 1
      (fun i _ => h1 i)
  have hright : (l:ℝ) ≤ M k/(b:ℝ)^l :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hK)
  unfold freq
  rw [div_le_iff₀ (by positivity)]
  have hs := sum_range_add (hit b (y k) l w) (M k-l) l
  rw [Nat.sub_add_cancel hl] at hs
  rw [hs]
  apply le_trans (add_le_add left (right.trans hright))
  exact le_of_eq (by ring)

end TMWindowsNormal
