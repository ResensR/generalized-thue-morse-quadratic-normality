import TMGridMass

/-! Sum over both initial positions using a single shared path. -/
namespace TMShared
open TMSelector TMEquation11 TMPhysical
open scoped Classical

theorem indicators (P : ℕ → Prop) (a J : ℕ) :
    (∑ i ∈ Finset.Icc a J, indicator (P i)) = TMSpacing.count P a J := by
  simp [TMSpacing.count,indicator,Finset.sum_boole]

theorem edge (N J : ℕ) :
    (∑ i ∈ Finset.Icc 1 J, indicator (i < 3*N)) ≤ 3*N := by
  rw [indicators]
  unfold TMSpacing.count
  apply le_trans _ (Finset.card_range (3*N)).le
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi
  exact Finset.mem_range.mpr hi.2

theorem average {b : ℕ} (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (V U D : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ l N : ℕ, 2^n ≤ D*N → 64*(V+3) ≤ N → 2*n ≤ N →
    ∀ ε ∈ K, TMWindows.negatives ε (n+l) = N →
      let J := 2^n
      let A := 2^(V+1)
      (U+1)*A*(∑ j ∈ Finset.Icc 1 J, ∑ i ∈ Finset.Icc 1 J,
        count l (close b ε n l i j V)) ≤
      J*((U+1)*((16*V+42)*J + A*(6*N)) + A*(J+U))*2^l := by
  obtain ⟨n₀,hs⟩ := TMGridMass.sparse hb K hc hK V U D
  refine ⟨n₀,?_⟩
  intro n hn l N hJ hv hk ε hε hN
  let J := 2^n
  let A := 2^(V+1)
  let S := Finset.Icc 1 J
  have card : S.card = J := by simp [S]
  let P := fun i j => 3*N ≤ i ∧ nearGrid V (N/32) (modulus b n)
      (TMError.sub (point b ε n i) (point b ε n j))
  have density (j : ℕ) : (U+1)*(∑ i ∈ S, indicator (P i j)) ≤ J+U := by
    have aux := hs n hn N hJ hv ε hε (point b ε n j)
    apply le_trans _ aux
    apply Nat.mul_le_mul_left
    unfold S
    rw [indicators (fun i => P i j)]
    unfold TMSpacing.nearCount TMSpacing.count
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    obtain ⟨h,ha,hp⟩ := hi
    exact ⟨⟨ha,h.2⟩,hp⟩
  have pair (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) :
      A*count l (close b ε n l i j V) ≤
        (16*V+42+A*(indicator (i < 3*N)+indicator (j < 3*N)+indicator (P i j)))*2^l := by
    by_cases h : 3*N ≤ i ∧ 3*N ≤ j
    · simpa [P, h.1, Nat.not_lt.mpr h.1, Nat.not_lt.mpr h.2, indicator] using
        physical hb ε n l i j V N hN hk (by omega) h.1 (Finset.mem_Icc.mp hi).2 h.2
          (Finset.mem_Icc.mp hj).2
    · apply le_trans (Nat.mul_le_mul_left A (count_all _ _))
      apply Nat.mul_le_mul_right
      have hh : 1 ≤ indicator (i < 3*N)+indicator (j < 3*N)+indicator (P i j) := by
        unfold indicator
        split_ifs <;> omega
      exact le_trans (Nat.le_mul_of_pos_right _ hh) (Nat.le_add_left _ _)
  have bd (j : ℕ) (hj : j ∈ S) :
      (U+1)*A*(∑ i ∈ S, count l (close b ε n l i j V)) ≤
        ((U+1)*((16*V+42)*J+A*(3*N+J*indicator (j < 3*N)))+A*(J+U))*2^l := by
    rw [mul_assoc,Finset.mul_sum]
    apply le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun i hi => pair i j hi hj)))
    rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,card]
    simp only [smul_eq_mul]
    have he : (∑ i ∈ S, indicator (i < 3*N)) ≤ 3*N := edge _ _
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    calc
      _ = (U+1)*((16*V+42)*J+A*((∑ i ∈ S, indicator (i < 3*N))+J*indicator (j < 3*N)))+
        A*((U+1)*(∑ i ∈ S, indicator (P i j))) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right he _)) _)) (Nat.mul_le_mul_left _ (density j))
  dsimp only
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum bd)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_const, ← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,
    Finset.sum_const,card]
  simp only [smul_eq_mul]
  have he : (∑ i ∈ S, indicator (i < 3*N)) ≤ 3*N := edge _ _
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left J he) _)) _)) _)
  exact le_of_eq (by unfold A J; ring)

end TMShared
