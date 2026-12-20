import TMPhysical
import TMSpacing
import TMClosePair
import TMNoRun

/-! Uniformly sparse visits to every translated grid in §5.3.
The translation may vary with the mask and the scale. -/
namespace TMGridMass
open TMProduct TMPhysical TMRunDigits

variable {b : ℕ}

theorem lags (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (V r : ℕ) (hr : 1 ≤ r) (U : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K, ∀ u : ℕ, 0 < u → u ≤ U →
      ¬ LongRun b (2^k) (2^(k+r)) ((2:ℤ)^V*((b:ℤ)^u-1)*(L b ε (k+r))^2) := by
  induction U with
  | zero => exact ⟨0,fun _ _ _ _ _ h h' => by omega⟩
  | succ U ih =>
    obtain ⟨a,ha⟩ := ih
    have hp : 1 < (b:ℤ)^(U+1) := one_lt_pow₀ (by omega) (by omega)
    have hm : (2:ℤ)^V*((b:ℤ)^(U+1)-1) ≠ 0 :=
      mul_ne_zero (by positivity) (by omega)
    obtain ⟨c,hc'⟩ := TMNoRun.forbid hb K hc hK _ hm r hr
    refine ⟨max a c,?_⟩
    intro k hk ε hε u hu hu'
    by_cases h : u = U+1
    · subst u
      exact hc' k (by omega) ε hε
    · exact ha k (by omega) ε hε u hu (by omega)

theorem scale {D k r N V : ℕ} (hb : 2 ≤ b)
    (hr : 192*b*D ≤ 2^r) (hn : 2^(k+r) ≤ D*N) (hv : 64*(V+3) ≤ N) :
    3*2^k ≤ N ∧ 8*2^V*b^(3*2^k) ≤ 2^(N/32) := by
  have hd : 0 < D := Nat.pos_of_mul_pos_right ((by positivity : 0 < 2^(k+r)).trans_le hn)
  have h : 64*(b*(3*2^k)) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = 2^k*(192*b*D) := by ring
      _ ≤ 2^k*2^r := Nat.mul_le_mul_left _ hr
      _ ≤ D*N := by rwa [← pow_add]
  have h' : 3*2^k ≤ b*(3*2^k) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by omega,?_⟩
  calc
    _ ≤ 2^3 * 2^V * (2^b)^(3*2^k) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For J = 2^n at most D times N, coincidence density is at most
1/(U+1) plus U/((U+1)*J), for any fixed U and all sufficiently large n. -/
theorem sparse (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (V U D : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, 2^n ≤ D*N → 64*(V+3) ≤ N →
    ∀ ε ∈ K, ∀ w : TMKernel.Col,
      (U+1)*TMSpacing.nearCount (point b ε n) w V (N/32) (modulus b n) (3*N) (2^n)
        ≤ 2^n+U := by
  let r := 192*b*D + 1
  have hr : 192*b*D ≤ 2^r := by
    have ht : r < 2^r := Nat.lt_two_pow_self
    unfold r at *
    omega
  obtain ⟨k₀,hk₀⟩ := lags hb K hc hK V r (by unfold r; omega) U
  refine ⟨k₀+r,?_⟩
  intro n hn N hJ hv ε hε w
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ n by omega)
  obtain ⟨hH,ht⟩ := scale hb hr hJ hv
  have hl := L_strict hb ε (k+r)
  refine (TMSpacing.near_bound ?_).trans (Nat.sub_le_iff_le_add.mpr ?_)
  case refine_2 => omega
  intro i u hu hu' hui hai hij ha hc'
  exact hk₀ k (by omega) ε hε u hu hu'
    (TMClosePair.close_pair (J:=2^(k+r)) (L:=L b ε (k+r)) (i:=i) (u:=u) (w:=w)
      hb (by positivity) hl.1.le hl.2 hui hij (by omega) (by omega) ht ha hc')

end TMGridMass
