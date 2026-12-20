import TMSeries

/-!
# The actual copy/complement process

At stage k the word has length 2^k. The current rule changes only
the appended half. Every later word begins with the whole current word.
-/
namespace TMGenerator
open TMSeries TMProduct Finset Filter Topology

def stage (ε : ℕ → Bool) : ℕ → List Bool
  | 0 => [false]
  | k+1 =>
    let w := stage ε k
    w ++ if ε k then w.map Bool.not else w

@[simp] theorem length_stage (ε : ℕ → Bool) (k : ℕ) : (stage ε k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : ε k <;> simp [stage,ih,h,pow_succ,Nat.mul_two]

theorem stage_prefix (ε : ℕ → Bool) {k l : ℕ} (h : k ≤ l) : stage ε k <+: stage ε l := by
  induction l, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ l _ ih =>
    apply ih.trans
    rw [stage]
    exact List.prefix_append _ _

theorem second (ε : ℕ → Bool) {k n : ℕ} (hn : n < 2^k) :
    digit ε (2^k+n) = if ε k then 1 - digit ε n else digit ε n := by
  rcases t_cases ε n with h|h <;> cases he : ε k <;>
    simp [digit,t_next ε hn,h,he,sign]

theorem at_stage (ε : ℕ → Bool) (k n : ℕ) (hn : n < (stage ε k).length) :
    (stage ε k)[n].toNat = digit ε n := by
  induction k generalizing n with
  | zero =>
    rw [length_stage,pow_zero] at hn
    have h : n = 0 := by omega
    subst n
    simp [stage,digit]
  | succ k ih =>
    simp only [stage] at hn ⊢
    by_cases h : n < (stage ε k).length
    · rw [List.getElem_append_left h,ih]
    · have hk := length_stage ε k
      have hn' : n-(stage ε k).length < (stage ε k).length := by
        rw [List.length_append] at hn
        split at hn <;> try rw [List.length_map] at hn
        all_goals omega
      have hd := second ε (k:=k) (n:=n-(stage ε k).length) (by omega)
      rw [show 2^k+(n-(stage ε k).length) = n by omega] at hd
      rw [List.getElem_append_right (by omega),hd,← ih _ hn']
      by_cases he : ε k = true
      · simp only [he, ↓reduceIte,List.getElem_map]
        cases (stage ε k)[n-(stage ε k).length] <;> rfl
      · simp [he]

/-- The n-th bit may be read after stage n because n < 2^n. -/
def bit (ε : ℕ → Bool) (n : ℕ) : Bool :=
  (stage ε n)[n]'(by rw [length_stage]; exact Nat.lt_two_pow_self)

theorem bit_digit (ε : ℕ → Bool) (n : ℕ) : (bit ε n).toNat = digit ε n :=
  at_stage ε n n _

theorem stable (ε : ℕ → Bool) (k n : ℕ) (hn : n < (stage ε k).length) :
    (stage ε k)[n] = bit ε n := by
  have h := (at_stage ε k n hn).trans (bit_digit ε n).symm
  cases h₁ : (stage ε k)[n] <;> cases h₂ : bit ε n <;> simp_all

/-- Two consecutive complement rules give a later zero at the sum
of their bit values. A copy gives a zero immediately at its own bit. -/
theorem later_zero (ε : ℕ → Bool) (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ digit ε n = 0 := by
  have ht : j < 2^j := Nat.lt_two_pow_self
  have hu : 2^j < 2^(j+1) := by rw [pow_succ]; omega
  have hp (k : ℕ) : digit ε (2^k) = if ε k then 1 else 0 := by
    simpa [digit] using second ε (k:=k) (n:=0) (by positivity)
  cases he : ε j
  · exact ⟨2^j,ht.le,by simp [hp,he]⟩
  cases hf : ε (j+1)
  · exact ⟨2^(j+1),by omega,by simp [hp,hf]⟩
  · exact ⟨2^(j+1)+2^j,by omega,by rw [second ε hu,hp]; simp [he,hf]⟩

noncomputable section

def read (b : ℕ) (ε : ℕ → Bool) : ℝ :=
  ∑' n, ((bit ε n).toNat:ℝ)/(b:ℝ)^(n+1)

theorem read_eq (b : ℕ) (ε : ℕ → Bool) : read b ε = c b ε := by
  simp only [read,bit_digit,c]

def value (b : ℕ) (w : List Bool) : ℝ :=
  ∑ i ∈ range w.length, ((w[i]?.getD false).toNat:ℝ)/(b:ℝ)^(i+1)

theorem value_stage (b : ℕ) (ε : ℕ → Bool) (k : ℕ) :
    value b (stage ε k) = ∑ i ∈ range (2^k), (digit ε i:ℝ)/(b:ℝ)^(i+1) := by
  rw [value,length_stage]
  refine sum_congr rfl ?_
  intro i hi
  have hi' : i < (stage ε k).length := by rw [length_stage]; exact mem_range.mp hi
  simp [List.getElem?_eq_getElem hi',at_stage ε k i hi']

theorem converge {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) :
    Tendsto (fun k => value b (stage ε k)) atTop (𝓝 (read b ε)) := by
  simp only [read_eq,value_stage]
  exact (digit_summable hb ε).hasSum.tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))

end
end TMGenerator
