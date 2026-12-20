import TMTag
import TMEnergyLimit

/-! A fixed finite set of rational tags attracts a vanishing fraction
of the actual inputs. -/
noncomputable section
namespace TMTagMass
open TMTag TMPhysical TMEnergyLimit Finset TMSelector
open scoped Classical

theorem mass {b : ℕ} (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (A E T : ℕ) :
    ∃ R k₀ : ℕ, 0 < R ∧ ∀ k ≥ k₀, ∀ ε ∈ K,
      T * (∑ i ∈ Icc 1 (2^k), indicator (∃ z ∈ tags A,
        tagged R (modulus b k) E z (point b ε k i))) ≤ 2^k := by
  obtain ⟨d,k₀,hs⟩ := TMEnergyLimit.atoms hb K hc hK ((tags A).card*T)
  let R := d*(E+E)+1
  have hr : 0 < R := Nat.succ_pos _
  refine ⟨R,k₀,hr,?_⟩
  intro k hk ε hε
  let P := fun (z : Label) (i : ℕ) => tagged R (modulus b k) E z (point b ε k i)
  let I := Icc 1 (2^k)
  have hz (z : Label) : (tags A).card*T * (∑ i ∈ I, indicator (P z i)) ≤ 2^k := by
    by_cases h : ∃ i, P z i
    · obtain ⟨i,hi⟩ := h
      apply le_trans _ (hs d le_rfl k hk ε hε (point b ε k i))
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro j _
      by_cases hj : P z j
      · rw [indicator_of_true hj,indicator_of_true
          (nearby hr (by unfold R; omega) hj hi)]
      · rw [indicator_of_false hj]
        exact Nat.zero_le _
    · push Not at h
      simp [indicator,h]
  have htag : 0 < (tags A).card := by
    apply card_pos.mpr
    refine ⟨(0,0,0),?_⟩
    simp [tags]
    positivity
  apply Nat.le_of_mul_le_mul_left _ htag
  rw [← mul_assoc]
  have hcount : (∑ i ∈ I, indicator (∃ z ∈ tags A, P z i)) ≤
      ∑ z ∈ tags A, ∑ i ∈ I, indicator (P z i) := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    by_cases h : ∃ z ∈ tags A, P z i
    · rw [indicator_of_true h]
      obtain ⟨z,hz',hi⟩ := h
      apply le_trans _ (single_le_sum (f:=fun z => indicator (P z i)) (fun _ _ => Nat.zero_le _) hz')
      rw [indicator_of_true hi]
    · rw [indicator_of_false h]
      exact Nat.zero_le _
  apply le_trans (Nat.mul_le_mul_left _ hcount)
  rw [Finset.mul_sum]
  simpa using sum_le_sum (s:=tags A) (fun z _ => hz z)

end TMTagMass
