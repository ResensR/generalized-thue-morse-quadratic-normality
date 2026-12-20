import TMAllLengths

/-!
# Digit semantics for the normality statement

A block of value w and length l is read from most significant to least
significant, including any leading zeros. All j in [0,N) are sampled,
so adjacent occurrences may overlap. The lower endpoint of a cylinder
belongs to it, as required by the terminating-expansion convention.
-/
noncomputable section
namespace TMWord
open TMNormal TMAllLengths Filter Topology
open scoped Classical

variable {b : ℕ}

theorem interval (hb : 2 ≤ b) (x : ℝ) (j l w : ℕ) :
    block b x j l = w ↔ Int.fract ((b:ℝ)^j*x) ∈
      Set.Ico ((w:ℝ)/(b:ℝ)^l) (((w:ℝ)+1)/(b:ℝ)^l) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hp : 0 < (b:ℝ)^l := by positivity
  rw [block, Nat.floor_eq_iff (mul_nonneg hp.le (Int.fract_nonneg _)),
    Set.mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp,mul_comm ((b:ℝ)^l)]

theorem last (hb : 2 ≤ b) (x : ℝ) (j l : ℕ) :
    block b x j (l+1) % b = block b x (j+l) 1 := by
  have h : block b x (j+l) 1 < b := by simpa using block_lt b hb x (j+l) 1
  rw [block_add,pow_one,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h]

theorem drop_suffix (hb : 2 ≤ b) (x : ℝ) (j l s : ℕ) :
    block b x j (l+s) / b^s = block b x j l := by
  rw [block_add,mul_comm (block _ _ _ _),Nat.mul_add_div (Nat.pow_pos (by omega : 0 < b)),
    Nat.div_eq_of_lt (block_lt b hb x (j+l) s),Nat.add_zero]

theorem block_iff (hb : 2 ≤ b) (x : ℝ) (j l w : ℕ) (hw : w < b^l) :
    block b x j l = w ↔ ∀ t < l, block b x (j+t) 1 = w / b^(l-1-t) % b := by
  constructor
  · rintro rfl t ht
    have h : block b x j l / b^(l-1-t) = block b x j (t+1) := by
      simpa only [show t+1+(l-1-t)=l by omega] using drop_suffix hb x j (t+1) (l-1-t)
    rw [h,last hb]
  · induction l generalizing w with
    | zero =>
      intro _
      have := block_lt b hb x j 0
      rw [pow_zero] at hw this
      omega
    | succ l ih =>
      intro h
      have hp : 0 < b := by omega
      have hw' : w/b < b^l := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [pow_succ] at hw)
      have high : block b x j l = w/b := by
        apply ih _ hw'
        intro t ht
        rw [h t (by omega), Nat.div_div_eq_div_mul,← pow_succ',
          show l-1-t+1=l+1-1-t by omega]
      have low : block b x (j+l) 1 = w%b := by simpa using h l (Nat.lt_succ_self l)
      rw [block_add,pow_one,high,low,mul_comm,Nat.div_add_mod]

/-- Explicit overlapping-word count, divided by the number of starting positions. -/
def wordFreq (b : ℕ) (x : ℝ) (l w N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun j => ∀ t < l,
    block b x (j+t) 1 = w / b^(l-1-t) % b)).card : ℝ) / N

theorem freq_eq (hb : 2 ≤ b) (x : ℝ) (l w : ℕ) (hw : w < b^l) (N : ℕ) :
    freq b x l w N = wordFreq b x l w N := by
  unfold wordFreq freq hit
  simp [block_iff hb x _ l w hw]

theorem normal_iff (hb : 2 ≤ b) (x : ℝ) :
    Normal b x ↔ ∀ l w : ℕ, w < b^l →
      Tendsto (wordFreq b x l w) atTop (𝓝 (1/(b:ℝ)^l)) := by
  unfold Normal
  refine forall_congr' fun l => forall_congr' fun w => forall_congr' fun hw => ?_
  rw [show freq b x l w = wordFreq b x l w from funext (freq_eq hb x l w hw)]

end TMWord
