import TMWord
import TMGenerator

/-! The real number read from the generated word has exactly the intended digits.
A later zero gives the strict endpoint bound even when the reading base is two. -/
noncomputable section
namespace TMReadDigits
open TMNormal TMSeries

def tail (b : ℕ) (ε : ℕ → Bool) (j : ℕ) :=
  ∑' i : ℕ, (digit ε (j+i):ℝ)/(b:ℝ)^(i+1)

variable {b : ℕ}

theorem tail_nonneg (b : ℕ) (ε : ℕ → Bool) (j : ℕ) : 0 ≤ tail b ε j :=
  tsum_nonneg (fun _ => by positivity)

theorem tail_dom (b : ℕ) (ε : ℕ → Bool) (j i : ℕ) :
    (digit ε (j+i):ℝ)/(b:ℝ)^(i+1) ≤ 1/(b:ℝ)^(i+1) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold digit
  split <;> norm_num

theorem tail_lt (hb : 2 ≤ b) (ε : ℕ → Bool) (j : ℕ) : tail b ε j < 1 := by
  obtain ⟨n,hn,hz⟩ := TMGenerator.later_zero ε j
  have h : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hb' : (0:ℝ) < b := by linarith
  have strict : (digit ε (j+(n-j)):ℝ)/(b:ℝ)^(n-j+1) < 1/(b:ℝ)^(n-j+1) := by
    rw [Nat.add_sub_of_le hn,hz,Nat.cast_zero,zero_div]
    positivity
  have hs := base_sum hb
  have lt : tail b ε j < ∑' i : ℕ, 1/(b:ℝ)^(i+1) :=
    Summable.tsum_lt_tsum_of_nonneg (fun i => by positivity) (tail_dom b ε j) strict
      hs.summable
  rw [hs.tsum_eq] at lt
  exact lt.trans_le ((div_le_one (by linarith : 0 < (b:ℝ)-1)).mpr (by linarith))

theorem step (hb : 2 ≤ b) (ε : ℕ → Bool) (j : ℕ) :
    (b:ℝ) * tail b ε j = tail b ε (j+1) + digit ε j := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hs : Summable (fun i : ℕ => (digit ε (j+i):ℝ)/(b:ℝ)^(i+1)) := by
    refine Summable.of_norm_bounded (base_sum hb).summable fun i => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (digit ε (j+i):ℝ)/(b:ℝ)^(i+1))]
    exact tail_dom _ _ _ _
  unfold tail
  rw [hs.tsum_eq_zero_add,mul_add,Nat.add_zero,zero_add,pow_one,
    mul_div_cancel₀ _ hp.ne',add_comm,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [show j+(i+1)=j+1+i by omega,pow_succ (b:ℝ) (i+1)]
  field_simp

theorem expansion (hb : 2 ≤ b) (ε : ℕ → Bool) (j : ℕ) :
    ∃ p : ℕ, (b:ℝ)^j * c b ε = tail b ε j + p := by
  induction j with
  | zero => exact ⟨0,by simp [tail,c]⟩
  | succ j ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨digit ε j + b*p,?_⟩
    rw [pow_succ',mul_assoc,hp,mul_add,step hb]
    push_cast
    ring

theorem read (hb : 2 ≤ b) (ε : ℕ → Bool) (j : ℕ) :
    block b (c b ε) j 1 = digit ε j := by
  obtain ⟨p,hp⟩ := expansion hb ε j
  rw [block,pow_one,hp,Int.fract_add_natCast,
    Int.fract_eq_self.mpr ⟨tail_nonneg _ _ _,tail_lt hb _ _⟩,step hb,
    Nat.floor_add_natCast (tail_nonneg _ _ _)]
  have h : ⌊tail b ε (j+1)⌋₊ = 0 :=
    (Nat.floor_eq_iff (tail_nonneg _ _ _)).mpr (by
      rw [Nat.cast_zero,zero_add]
      exact ⟨tail_nonneg _ _ _,tail_lt hb _ _⟩)
  rw [h,zero_add]

theorem read_generated (hb : 2 ≤ b) (ε : ℕ → Bool) (j : ℕ) :
    block b (TMGenerator.read b ε) j 1 = (TMGenerator.bit ε j).toNat := by
  rw [TMGenerator.read_eq,read hb,TMGenerator.bit_digit]

end TMReadDigits
