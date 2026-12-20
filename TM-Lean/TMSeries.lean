import TMProduct

/-!
# Reading the signed product as a digit series (§§1, 3, 5.1)

The mask selects a sign precisely at each set binary bit of the index.
We identify the actual finite word with the integer recursion, prove that
reversal does not affect its square, and identify the real limit by an
absolutely convergent series. The final continuity result is uniform over
the full space of masks, not just masks with bounded gaps.
-/
noncomputable section
namespace TMSeries
open TMProduct Finset Filter Topology

/-- Product over the nonzero binary positions of n. Bits ≥ n are zero. -/
def t (ε : ℕ → Bool) (n : ℕ) : ℤ :=
  ∏ i ∈ range n, if n.testBit i then sign (ε i) else 1

/-- Taking exactly k binary positions gives the same sign for n < 2^k. -/
theorem t_eq (ε : ℕ → Bool) {n k : ℕ} (h : n < 2^k) :
    t ε n = ∏ i ∈ range k, if n.testBit i then sign (ε i) else 1 := by
  let f := fun i => if n.testBit i then sign (ε i) else 1
  have ext (a c : ℕ) (ha : n < 2^a) (hac : a ≤ c) :
      (∏ i ∈ range a, f i) = ∏ i ∈ range c, f i := by
    refine prod_subset (range_mono hac) ?_
    intro i _ hi
    have hai : a ≤ i := Nat.le_of_not_lt (fun hlt => hi (mem_range.mpr hlt))
    have hz := Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) hai))
    simp [f, hz]
  rcases le_total n k with hnk | hkn
  · exact ext n k Nat.lt_two_pow_self hnk
  · exact (ext k n h hkn).symm

@[simp] theorem t_zero (ε : ℕ → Bool) : t ε 0 = 1 := by simp [t]

theorem t_sq (ε : ℕ → Bool) (n : ℕ) : t ε n ^ 2 = 1 := by
  unfold t
  rw [← prod_pow]
  apply prod_eq_one
  intro i _
  cases n.testBit i <;> cases ε i <;> simp [sign]

theorem t_cases (ε : ℕ → Bool) (n : ℕ) : t ε n = 1 ∨ t ε n = -1 :=
  sq_eq_one_iff.mp (t_sq ε n)

/-- Copy for a positive sign and complement for a negative sign. -/
theorem t_next (ε : ℕ → Bool) {n k : ℕ} (hn : n < 2^k) :
    t ε (2^k + n) = sign (ε k) * t ε n := by
  have hlt : 2^k + n < 2^(k+1) := by rw [Nat.pow_succ]; omega
  rw [t_eq ε hlt, prod_range_succ, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow hn, t_eq ε hn, mul_comm (sign (ε k))]
  simp only [Bool.not_false, ite_true]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]

theorem t_reverse (ε : ℕ → Bool) {n k : ℕ} (hn : n < 2^k) :
    t ε (2^k - 1 - n) = t ε (2^k - 1) * t ε n := by
  rw [t_eq ε (show 2^k-1-n < 2^k by omega),
      t_eq ε (show 2^k-1 < 2^k by omega), t_eq ε hn, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  rw [show 2^k-1-n = 2^k-(n+1) by omega, Nat.testBit_two_pow_sub_succ hn,
      Nat.testBit_two_pow_sub_one]
  cases n.testBit i <;> cases ε i <;> simp [sign, hlt]

/-- Exact high-to-low digit expansion over the integers. -/
theorem L_prefix (b : ℕ) (ε : ℕ → Bool) (k : ℕ) :
    L b ε k = ∑ n ∈ range (2^k), t ε n * (b : ℤ)^(2^k - 1 - n) := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    rw [L, X, ih, add_mul, mul_sum, mul_sum, Nat.pow_succ, Nat.mul_two,
      sum_range_add]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro n hn
      have hlt := mem_range.mp hn
      rw [show 2^k+2^k-1-n = 2^k + (2^k-1-n) by omega, pow_add]
      ac_rfl
    · apply sum_congr rfl
      intro n hn
      have hlt := mem_range.mp hn
      rw [t_next ε hlt, show 2^k+2^k-1-(2^k+n) = 2^k-1-n by omega]
      ac_rfl

/-- Exact low-to-high expansion with the overall reversal sign. -/
theorem L_reversed (b : ℕ) (ε : ℕ → Bool) (k : ℕ) :
    L b ε k = t ε (2^k-1) * ∑ n ∈ range (2^k), t ε n * (b : ℤ)^n := by
  rw [L_prefix, ← sum_range_reflect, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hlt := mem_range.mp hn
  rw [t_reverse ε hlt, show 2^k - 1 - (2^k - 1 - n) = n by omega, mul_assoc]

theorem square_reversed (b : ℕ) (ε : ℕ → Bool) (k : ℕ) :
    L b ε k ^ 2 = (∑ n ∈ range (2^k), t ε n * (b : ℤ)^n)^2 := by
  rw [L_reversed, mul_pow, t_sq, one_mul]

/-- A binary digit, also when it is read in a larger base. -/
def digit (ε : ℕ → Bool) (n : ℕ) : ℕ := if t ε n = 1 then 0 else 1

theorem t_digit (ε : ℕ → Bool) (n : ℕ) :
    (t ε n : ℝ) = 1 - 2 * (digit ε n : ℝ) := by
  rcases t_cases ε n with h | h <;> norm_num [digit, h]

variable {b : ℕ}

theorem approx_prefix (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    approx b ε k = ∑ n ∈ range (2^k), (t ε n : ℝ) / (b : ℝ)^(n+1) := by
  have bp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [approx, L_prefix, X, Int.cast_sum, Int.cast_pow, Int.cast_natCast, sum_div]
  apply sum_congr rfl
  intro n hn
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hlt := mem_range.mp hn
  apply (div_eq_div_iff (pow_ne_zero _ bp.ne') (pow_ne_zero _ bp.ne')).mpr
  rw [mul_assoc, ← pow_add, show 2^k-1-n+(n+1) = 2^k by omega]

theorem base_sum (hb : 2 ≤ b) :
    HasSum (fun n : ℕ => 1 / (b : ℝ)^(n+1)) (1 / ((b : ℝ) - 1)) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have bp : (0 : ℝ) < b := by linarith
  have bh : (1 : ℝ) / b < 1 := by simpa using one_div_lt_one_div_of_lt zero_lt_one hb'
  have h := (hasSum_geometric_of_lt_one (by positivity) bh).mul_left (1 / (b : ℝ))
  have he : 1 / (b : ℝ) * (1 - 1 / (b : ℝ))⁻¹ = 1 / ((b : ℝ) - 1) := by
    have hp : (0 : ℝ) < b - 1 := by linarith
    have hq : (0 : ℝ) < 1 - 1 / b := by linarith
    field_simp
  rw [he] at h
  apply h.congr_fun
  intro n
  rw [← pow_succ', one_div_pow]

theorem sign_summable (hb : 2 ≤ b) (ε : ℕ → Bool) :
    Summable (fun n => (t ε n : ℝ) / (b : ℝ)^(n+1)) := by
  refine Summable.of_norm_bounded (base_sum hb).summable (fun n => ?_)
  have ha : |(t ε n : ℝ)| = 1 := by
    rcases t_cases ε n with h | h <;> simp [h]
  rw [Real.norm_eq_abs, abs_div, ha, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)^(n+1))]

/-- The infinite digit series sums to the product-model limit. -/
theorem signed_sum (hb : 2 ≤ b) (ε : ℕ → Bool) :
    HasSum (fun n => (t ε n : ℝ) / (b : ℝ)^(n+1)) (τ b ε) := by
  have h := sign_summable hb ε
  apply h.hasSum_iff.mpr
  have sub : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have seq := h.hasSum.tendsto_sum_nat.comp sub
  exact tendsto_nhds_unique seq (by
    simpa only [Function.comp_def, ← approx_prefix hb] using tendsto_approx hb ε)

theorem τ_eq_series (hb : 2 ≤ b) (ε : ℕ → Bool) :
    τ b ε = ∑' n, (t ε n : ℝ) / (b : ℝ)^(n+1) :=
  (signed_sum hb ε).tsum_eq.symm

/-- The unsigned constant in reading base b. -/
def c (b : ℕ) (ε : ℕ → Bool) := ∑' n, (digit ε n : ℝ) / (b : ℝ)^(n+1)

theorem digit_summable (hb : 2 ≤ b) (ε : ℕ → Bool) :
    Summable (fun n => (digit ε n : ℝ) / (b : ℝ)^(n+1)) := by
  refine Summable.of_norm_bounded (base_sum hb).summable (fun n => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (digit ε n : ℝ) / (b : ℝ)^(n+1))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold digit
  split <;> norm_num

theorem τ_eq_c (hb : 2 ≤ b) (ε : ℕ → Bool) :
    τ b ε = 1 / ((b : ℝ) - 1) - 2 * c b ε := by
  have h := (base_sum hb).sub ((digit_summable hb ε).hasSum.mul_left (2 : ℝ))
  apply (signed_sum hb ε).unique
  apply h.congr_fun
  intro n
  rw [t_digit, sub_div, mul_div_assoc]

/-- Uniform convergence, even over all masks simultaneously. -/
theorem uniform (hb : 2 ≤ b) :
    TendstoUniformly (fun k ε => approx b ε k) (τ b) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with k hk
  intro ε
  rw [Real.dist_eq]
  exact ((tail_bound hb ε k).trans (radius_le hb ε k)).trans_lt hk

theorem continuous_τ (hb : 2 ≤ b) : Continuous (τ b) := by
  apply (uniform hb).continuous
  apply Frequently.of_forall
  intro k
  induction k with
  | zero =>
    change Continuous (fun _ : ℕ → Bool => (1 : ℤ) / (X b 0 : ℝ))
    exact continuous_const
  | succ k ih =>
    simp_rw [approx_succ hb]
    have hc : Continuous (fun ε : ℕ → Bool => if ε k then (-1 : ℝ) else 1) :=
      (continuous_of_discreteTopology (f := fun e : Bool => if e then (-1 : ℝ) else 1)).comp
        (continuous_apply k)
    exact ih.mul (continuous_const.add (hc.mul continuous_const))

end TMSeries
