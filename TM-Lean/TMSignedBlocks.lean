import TMNormal

/-!
Every aligned block of a fixed dyadic length has only two possible signs.
For a fixed offset modulo a long enough power of two, the signed base-b
expansion of τ has at most four possible length-l prefixes. We keep the
signed values, avoiding all ambiguities from terminal maximal digits.
-/
noncomputable section
namespace TMSignedBlocks
open TMProduct TMSeries Finset

def word (b : ℕ) (ε : ℕ → Bool) (j l : ℕ) : ℤ :=
  ∑ i ∈ range l, t ε (j+i) * (b:ℤ)^(l-1-i)

theorem aligned (ε : ℕ → Bool) (k d : ℕ) {u : ℕ} (hu : u < 2^k) :
    t ε (2^k*d+u) = t ε (2^k*d)*t ε u := by
  let n := 2^k*d+u+1
  rw [t_eq ε (k:=n) (by have : n < 2^n := Nat.lt_two_pow_self; omega),
    t_eq ε (n:=2^k*d) (k:=n) (by have : n < 2^n := Nat.lt_two_pow_self; omega),
    t_eq ε (n:=u) (k:=n) (by have : n < 2^n := Nat.lt_two_pow_self; omega),
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Nat.testBit_two_pow_mul_add d hu, Nat.testBit_two_pow_mul]
  by_cases h : i < k
  · simp [h,not_le.mpr h]
  · have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (not_lt.mp h)))
    simp [h,not_lt.mp h,hz]

def shape (b : ℕ) (ε : ℕ → Bool) (k r l : ℕ) (s : Bool × Bool) : ℤ :=
  ∑ i ∈ range l,
    (if r+i < 2^k then sign s.1*t ε (r+i) else sign s.2*t ε (r+i-2^k)) *
    (b:ℤ)^(l-1-i)

theorem four (b : ℕ) (ε : ℕ → Bool) {k r l : ℕ} (hr : r < 2^k) (hl : l ≤ 2^k)
    (d : ℕ) : ∃ s : Bool × Bool, word b ε (r + 2^k*d) l = shape b ε k r l s := by
  have aux (i : ℕ) : ∃ s, t ε i = sign s := by
    rcases t_cases ε i with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨u,hu⟩ := aux (2^k*d)
  obtain ⟨v,hv⟩ := aux (2^k*(d+1))
  refine ⟨(u,v),sum_congr rfl ?_⟩
  intro i hi
  have := mem_range.mp hi
  simp only
  split
  next h => rw [show r+2^k*d+i = 2^k*d+(r+i) by omega,aligned ε k d h,hu]
  next h =>
    rw [show r+2^k*d+i = 2^k*(d+1)+(r+i-2^k) by rw [Nat.mul_succ]; omega,
        aligned ε k (d+1) (by omega),hv]

variable {b : ℕ}

theorem approx_word (hb : 2 ≤ b) (ε : ℕ → Bool) (j : ℕ) :
    |(b:ℝ)^j*τ b ε - word b ε 0 j| ≤ 1 := by
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h := (sign_summable hb ε).sum_add_tsum_nat_add j
  have sid := τ_eq_series hb ε
  rw [sid, ← h,mul_add]
  have eq : (b:ℝ)^j * (∑ i ∈ range j, (t ε i:ℝ)/(b:ℝ)^(i+1)) = (word b ε 0 j:ℝ) := by
    simp only [word, Nat.zero_add, Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [← mul_div_assoc, div_eq_iff (by positivity), mul_assoc, ← pow_add,
        show j-1-i+(i+1)=j by omega,mul_comm]
  rw [eq,add_sub_cancel_left,← tsum_mul_left]
  have ht (i : ℕ) :
      ‖(b:ℝ)^j * ((t ε (i+j):ℝ)/(b:ℝ)^(i+j+1))‖ = 1/(b:ℝ)^(i+1) := by
    have ha : |(t ε (i+j):ℝ)| = 1 := by
      rcases t_cases ε (i+j) with h|h <;> simp [h]
    rw [Real.norm_eq_abs, abs_mul, abs_div, ha, abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^j),
      abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^(i+j+1)),show i+j+1=i+1+j by omega, pow_add]
    field_simp
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simp_rw [ht]
    exact (base_sum hb).summable
  · simp_rw [ht,(base_sum hb).tsum_eq]
    exact (div_le_iff₀ (by linarith : (0:ℝ) < b-1)).mpr (by linarith)

theorem word_add (b : ℕ) (ε : ℕ → Bool) (j l : ℕ) :
    word b ε 0 (j+l) = (b:ℤ)^l*word b ε 0 j + word b ε j l := by
  simp only [word, Nat.zero_add, sum_range_add,mul_sum]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show j+l-1-i=l+(j-1-i) by omega,pow_add,mul_left_comm]
  · apply sum_congr rfl
    intro i hi
    rw [show j+l-1-(j+i) = l-1-i by omega]

end TMSignedBlocks
