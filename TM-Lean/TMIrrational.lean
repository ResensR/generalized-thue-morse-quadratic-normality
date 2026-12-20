import TMProduct
import TMAnalytic

/-!
# Arithmetic separation for τ² (§5.1)

One admissible Padé scale gives separation from every integer after
multiplication by any fixed nonzero m with 96 |m| ≤ X. In a compact
family, a finite collection of negative-coordinate cylinders provides
a uniform upper bound on the required scale. No continuity lemma for
the infinite product is needed.
-/

namespace TMIrrational
open TMProduct

def Infinite (ε : ℕ → Bool) : Prop := ∀ n, ∃ k, n ≤ k ∧ ε k = true

variable {b : ℕ}

private theorem gap (m j A B : ℤ) (t x : ℝ)
    (hm : m ≠ 0) (h : 96 * |(m:ℝ)| ≤ x) (hx : 2 ≤ x)
    (hB : 0 < (B:ℝ)) (hB' : (B:ℝ) ≤ 32*x^4)
    (hl : 1/x^3 ≤ |(B:ℝ)*t-A|) (hu : |(B:ℝ)*t-A| ≤ 48/x) :
    1/(32*x^7) ≤ |(m:ℝ)*t-j| := by
  have hx0 : 0 < x := by linarith
  have hml : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hmu : |(m:ℝ)*((B:ℝ)*t-A)| ≤ 1/2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hx0]
    linarith
  let D : ℤ := B*j - m*A
  have eq : (m:ℝ)*((B:ℝ)*t-A) - D = (B:ℝ)*((m:ℝ)*t-j) := by
    dsimp only [D]
    push_cast
    ring
  have low : 1/x^3 ≤ |(B:ℝ)*((m:ℝ)*t-j)| := by
    rw [← eq]
    by_cases hd : D = 0
    · rw [hd,Int.cast_zero,sub_zero,abs_mul]
      exact hl.trans (le_mul_of_one_le_left (abs_nonneg _) hml)
    · have hd' : 1 ≤ |(D:ℝ)| := by exact_mod_cast Int.one_le_abs hd
      have hx3 : 2 ≤ x^3 :=
        le_trans (show (2:ℝ) ≤ 2^3 by norm_num) (by gcongr)
      have hsmall : 1/x^3 ≤ 1/2 := by gcongr
      rw [abs_sub_comm]
      exact hsmall.trans ((show (1:ℝ)/2 ≤ |(D:ℝ)| - |(m:ℝ)*((B:ℝ)*t-A)| by
        linarith).trans (abs_sub_abs_le_abs_sub _ _))
  rw [abs_mul,abs_of_pos hB] at low
  calc
    1/(32*x^7) = (1/x^3)/(32*x^4) := by field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 32*x^4)).mpr (by
      rw [mul_comm]
      exact low.trans (mul_le_mul_of_nonneg_right hB' (abs_nonneg _)))

/-- A quantitative alternative to the irrationality argument at one scale. -/
theorem separation (hb : 2 ≤ b) (ε : ℕ → Bool) (l : ℕ) (he : ε (l+1) = true)
    (hX : 4096 ≤ X b l) (m j : ℤ) (hm : m ≠ 0) (h : 96 * |m| ≤ X b l) :
    1/(32*(X b l : ℝ)^7) ≤ |(m:ℝ) * τ b ε ^ 2 - j| := by
  obtain ⟨w,hw,ht⟩ := factorization hb ε l he
  obtain ⟨hl,hl'⟩ := L_bounds hb ε l
  obtain ⟨A,B,hB,hB',_,h₁,h₂⟩ :=
    TMAnalytic.pade _ _ _ _ _ _ hX hl hl' hw ht
  apply gap m j A B _ _ hm (by exact_mod_cast h) (X_two hb l)
    (by exact_mod_cast hB) (by exact_mod_cast hB') _ h₂
  have hx0 : 0 < (X b l : ℝ) := by linarith [X_two hb l]
  have hL : 1 ≤ (L b ε l : ℝ) := by exact_mod_cast (show 1 ≤ L b ε l by omega)
  refine le_trans ?_ h₁
  field_simp
  nlinarith

private theorem after (ε : ℕ → Bool) (he : Infinite ε) (n : ℕ) :
    ∃ l, n ≤ l ∧ ε (l+1) = true := by
  obtain ⟨k,hk,h⟩ := he (n+1)
  cases k with
  | zero => omega
  | succ l => exact ⟨l,by omega,h⟩

theorem obstruction (hb : 2 ≤ b) (ε : ℕ → Bool) (hε : Infinite ε)
    (m j : ℤ) (hm : m ≠ 0) : (m:ℝ) * τ b ε ^ 2 ≠ (j:ℝ) := by
  obtain ⟨l,hl,he⟩ := after ε hε (4096+96*m.natAbs)
  have hx := X_ge hb l
  have hab := Int.natCast_natAbs m
  have hs := separation hb ε l he (by omega) m j hm (by omega)
  have hx0 : 0 < (X b l : ℝ) := by linarith [X_two hb l]
  intro heq
  rw [heq,sub_self,abs_zero] at hs
  exact (not_lt.mpr hs) (by positivity)

/-- The conclusion unfolds the standard real irrationality predicate. -/
theorem irrational (hb : 2 ≤ b) (ε : ℕ → Bool) (hε : Infinite ε) :
    τ b ε ^ 2 ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨q,hq⟩
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  apply obstruction hb ε hε (q.den:ℤ) q.num (by exact_mod_cast q.den_pos.ne')
  rw [← hq,Rat.cast_def,Int.cast_natCast]
  field_simp

/-- A compact family of sign sequences with infinitely many negative
signs admits a finite common search interval above each cutoff. -/
theorem bounded_search (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, Infinite ε) (n : ℕ) :
    ∃ N, ∀ ε ∈ K, ∃ l, n ≤ l ∧ l ≤ N ∧ ε (l+1) = true := by
  let U (r : ℕ) := {ε : ℕ → Bool | ε (n+r+1) = true}
  have ho (r : ℕ) : IsOpen (U r) := by
    change IsOpen ((fun ε : ℕ → Bool => ε (n+r+1)) ⁻¹' ({true} : Set Bool))
    exact (isOpen_discrete _).preimage (continuous_apply _)
  have hs : K ⊆ ⋃ r, U r := by
    intro ε hε
    obtain ⟨l,hl,he⟩ := after ε (hK ε hε) n
    exact Set.mem_iUnion.mpr ⟨l-n,by simpa [U,Nat.add_sub_of_le hl] using he⟩
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover U ho hs
  refine ⟨n + T.sup id,?_⟩
  intro ε hε
  obtain ⟨r,hr,he⟩ := Set.mem_iUnion₂.mp (hT hε)
  exact ⟨n+r,by omega,Nat.add_le_add_left (Finset.le_sup (f:=id) hr) n,he⟩

/-- Explicit common gap from an upper bound on the location of a
suitable minus sign. N may be arbitrarily large. -/
theorem uniform_at (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (M N : ℕ)
    (hK : ∀ ε ∈ K, ∃ l, 4096 + 96*M ≤ l ∧ l ≤ N ∧ ε (l+1) = true) :
    ∀ ε ∈ K, ∀ m j : ℤ, m ≠ 0 → |m| ≤ (M:ℤ) →
      1/(32*(X b N:ℝ)^7) ≤ |(m:ℝ) * τ b ε ^ 2 - j| := by
  intro ε hε m j hm hM
  obtain ⟨l,hl,hN,he⟩ := hK ε hε
  have hx := X_ge hb l
  have hs := separation hb ε l he (by omega) m j hm (by omega)
  have hx0 : 0 < (X b l : ℝ) := by linarith [X_two hb l]
  have hxle : (X b l : ℝ) ≤ (X b N : ℝ) := by
    have hb1 : (1:ℤ) ≤ (b:ℤ) := by omega
    exact Int.cast_le.mpr (pow_le_pow_right₀ hb1
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hN) : X b l ≤ X b N)
  exact le_trans (by gcongr) hs

/-- Uniform in the sign sequence, in all nonzero integer multipliers of
bounded size and in all target integers, without bounding the latter. -/
theorem uniform (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, Infinite ε) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ K, ∀ m j : ℤ, m ≠ 0 → |m| ≤ (M:ℤ) →
      δ ≤ |(m:ℝ) * τ b ε ^ 2 - j| := by
  obtain ⟨N,hN⟩ := bounded_search K hc hK (4096+96*M)
  have hx0 : 0 < (X b N : ℝ) := by linarith [X_two hb N]
  exact ⟨_,by positivity,uniform_at hb K M N hN⟩

end TMIrrational
