import TMGridOccupancy

/-! Sparse sets of occupied boxes carry arbitrarily little mass, uniformly
in the mask. The suffix length l is selected before the input level k. -/
noncomputable section
namespace TMGridSparse
open TMPlanar TMGridOccupancy
open scoped BigOperators

theorem scale (M R N T l : ℕ) (hr : 0 < R) (hm : 4*N+4 ≤ M)
    (hl : T^2*R^2*9*16*(64*M+50)+1 ≤ l) :
    ∃ V : ℕ, 2^(V+4) ≤ R*M^(4*l) ∧ T^2*(R^2*(N*M^2)^l)*(9*(16*V+50)) ≤ 2^(V+1) := by
  let t := Nat.log 2 (M^(4*l))
  let V := t-4
  have hp : 0 < M := by omega
  have ht : 4 ≤ t := by
    have : 2^4 ≤ M^(4*l) := le_trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ M) 4)
      (Nat.pow_le_pow_right hp (by omega))
    simpa only [t,Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) this
  have hV : V+4=t := by unfold V; omega
  have hv : V ≤ M*(4*l) := by
    have h : M^(4*l) ≤ 2^(M*(4*l)) := by
      rw [pow_mul 2 M]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have hu : t ≤ M*(4*l) := by
      simpa [t,Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b:=2) h
    omega
  refine ⟨V,?_,?_⟩
  · rw [hV]
    exact le_trans (Nat.pow_log_le_self 2 (by positivity)) (Nat.le_mul_of_pos_left _ hr)
  have strong : 16*(T^2*(R^2*(N*M^2)^l)*(9*(16*V+50))) ≤ M^(4*l) := by
    have hl' : l+1 ≤ 2^l := Nat.lt_two_pow_self
    have hh : T^2*R^2*9*16*(64*M+50)*(l+1) ≤ 4^l := by
      rw [show 4 = (2:ℕ)*2 by decide, mul_pow]
      exact Nat.mul_le_mul (by omega) hl'
    have hs : 4*(N*M^2) ≤ M^4 := by
      have hN : 4*N ≤ M^2 := by nlinarith
      rw [← mul_assoc, show M^4=M^2*M^2 by ring]
      exact Nat.mul_le_mul_right _ hN
    calc
      _ ≤ 16*(T^2*(R^2*(N*M^2)^l)*(9*((64*M+50)*(l+1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (by nlinarith)))
      _ = T^2*R^2*9*16*(64*M+50)*(l+1)*(N*M^2)^l := by ring
      _ ≤ 4^l*(N*M^2)^l := Nat.mul_le_mul_right _ hh
      _ ≤ _ := by
        rw [← mul_pow,pow_mul M]
        exact Nat.pow_le_pow_left hs _
  have ht' : M^(4*l) ≤ 16*2^(V+1) := by
    rw [show 16 = 2^4 by decide,←pow_add,show 4+(V+1) = t+1 by omega]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  exact Nat.le_of_mul_le_mul_left (strong.trans ht') (by decide)

theorem sparse {b : ℕ} (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (M R N : ℕ) (hr : 0 < R) (hm : 4*N+4 ≤ M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K, ∀ S : Finset (ℕ × ℕ),
      S.card ≤ R^2*(N*M^2)^l →
      (𝔼 j : Fin (2^k), if box (R*M^(4*l)) (pt b ε k j.val) ∈ S then (1:ℝ) else 0) ≤ δ := by
  obtain ⟨u,hu⟩ := exists_nat_one_div_lt hδ
  let T := u+1
  have ht : 0 < T := Nat.succ_pos _
  have ht' : 1/(T:ℝ) ≤ δ := by simpa [T] using hu.le
  refine ⟨T^2*R^2*9*16*(64*M+50)+1,?_⟩
  intro l hl
  obtain ⟨V,hV,hs⟩ := scale M R N T l hr hm hl
  obtain ⟨k₀,hk₀⟩ := TMEnergyLimit.pair_bound hb K hc hK V
  refine ⟨k₀,?_⟩
  intro k hk ε hε S hS
  let D := R*M^(4*l)
  apply le_trans _ ht'
  apply expect_le _ _ _ _ _ ht
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow]
  apply le_trans (Nat.mul_le_mul_left _ (visits_bound hb ε k D S))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(V+1))
  rw [← mul_assoc (T^2),mul_left_comm]
  apply le_trans (Nat.mul_le_mul_left _ (hk₀ k hk ε hε D hV))
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)).trans hs)

end TMGridSparse
