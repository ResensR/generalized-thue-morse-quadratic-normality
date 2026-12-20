import TMBlockOutput
import TMSegment
import TMExclude

/-!
# Uniform sublinear length of extreme runs (§5.1)

Two adjacent aligned observations eliminate one coordinate. For a fixed
number r of levels their determinant is odd and bounded independently
of k and of the mask. Thus one uniform exclusion for a finite set of
integer multipliers rules out all the runs under consideration.
-/
namespace TMNoRun
open TMProduct TMRunDigits
variable {b : ℕ}

/-- A single long run creates a nonzero multiplier in an explicit range. -/
theorem obstruction (hb : 2 ≤ b) (ε : ℕ → Bool) (h : ℤ) (hh : h ≠ 0)
    (k : ℕ) (s : List Bool) (hs : 1 ≤ s.length)
    (hr : LongRun b (2^k) (2^s.length * 2^k)
      (h * (TMConcrete.amplitude (X b k) (L b ε k) s)^2)) :
    ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ ((h.natAbs * (2 * 3^s.length * 3^s.length) : ℕ) : ℤ) ∧
      TMAligned.small (X b k) (TMLiftStep.den (X b k)) (m*L b ε k^2)
        (2 * 3^s.length * (1+h.natAbs + 8*3^s.length*h.natAbs)) := by
  have hD : 2 ≤ X b k := by have := X_ge hb k; omega
  obtain ⟨h₀,hL⟩ := L_strict hb ε k
  obtain ⟨i,_,hu,hv⟩ := TMBlockOutput.adjacent s (H:=2^k) hb (Nat.two_pow_pos k) h₀.le hL hr
  obtain ⟨ho,ht⟩ := TMAligned.aligned s (X b k) (L b ε k) h i (1+h.natAbs)
    hs hD h₀.le hL hu hv
  have hd : TMAligned.determinant s i ≠ 0 := by
    intro hd
    exact ho (hd ▸ dvd_zero _)
  refine ⟨h*TMAligned.determinant s i,mul_ne_zero hh hd,?_,ht⟩
  rw [Int.abs_eq_natAbs,Int.natAbs_mul]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (TMAligned.determinant_bound s i))

theorem obstruction_segment (hb : 2 ≤ b) (ε : ℕ → Bool) (h : ℤ) (hh : h ≠ 0)
    (k r : ℕ) (hr : 1 ≤ r)
    (hl : LongRun b (2^k) (2^(k+r)) (h*(L b ε (k+r))^2)) :
    ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ ((h.natAbs * (2 * 3^r * 3^r) : ℕ) : ℤ) ∧
      TMAligned.small (X b k) (TMLiftStep.den (X b k)) (m*L b ε k^2)
        (2 * 3^r * (1+h.natAbs + 8*3^r*h.natAbs)) := by
  have hlen := TMSegment.length_segment ε k r
  have hobs := obstruction hb ε h hh k (TMSegment.segment ε k r) (by omega)
  rw [hlen,TMSegment.amplitude_eq,Nat.mul_comm (2^r) (2^k),←Nat.pow_add] at hobs
  exact hobs hl


/-- The closed approximation event is itself eventually absent. -/
theorem forbid (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (h : ℤ) (hh : h ≠ 0)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K,
      ¬ LongRun b (2^k) (2^(k+r)) (h*(L b ε (k+r))^2) := by
  obtain ⟨k₀,hex⟩ := TMExclude.exclude hb K hc hK
    (2 * 3^r * (1+h.natAbs + 8*3^r*h.natAbs)) (h.natAbs * (2 * 3^r * 3^r))
  refine ⟨k₀,?_⟩
  intro k hk ε hε hl
  obtain ⟨m,hm,hm',ht⟩ := obstruction_segment hb ε h hh k r hr hl
  exact hex k hk ε hε m hm hm' ht

theorem fixed (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (h : ℤ) (hh : h ≠ 0)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K, ∀ j ℓ : ℕ, j+ℓ ≤ 2^(k+r) →
      Extreme b j ℓ (h*(L b ε (k+r))^2) → ℓ < 3*2^k := by
  obtain ⟨k₀,hf⟩ := forbid hb K hc hK h hh r hr
  refine ⟨k₀,?_⟩
  intro k hk ε hε j ℓ hj hℓ
  exact Nat.lt_of_not_ge (fun hl =>
    hf k hk ε hε (extreme_long b _ _ j ℓ _ hb hl hj hℓ))

/-- Uniform o(2^n), in integer form. The cutoff is independent of the
mask and the position of the extreme string. -/
theorem sublinear (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (h : ℤ) (hh : h ≠ 0) :
    ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε ∈ K, ∀ j ℓ : ℕ, j+ℓ ≤ 2^n →
      Extreme b j ℓ (h*(L b ε n)^2) → R*ℓ < 2^n := by
  intro R
  let r := 3*R+1
  obtain ⟨k₀,hf⟩ := fixed hb K hc hK h hh r (by unfold r; omega)
  refine ⟨k₀+r,?_⟩
  intro n hn ε hε j ℓ hj hℓ
  let k := n-r
  have he : k+r = n := by unfold k; omega
  rw [←he] at hj hℓ ⊢
  have hlen := hf k (by omega) ε hε j ℓ hj hℓ
  have hr : 3*R < 2^r := Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  calc
    _ ≤ R*(3*2^k) := Nat.mul_le_mul_left R hlen.le
    _ = (3*R)*2^k := by ac_rfl
    _ < 2^r*2^k := Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos _)
    _ = _ := by rw [Nat.mul_comm,←Nat.pow_add]

end TMNoRun
