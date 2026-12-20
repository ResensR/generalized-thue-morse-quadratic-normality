import TMMixing
import TMWindows

/-!
# From sign counts to a chain of wide blocks

The numerical threshold is in negative signs, not elapsed time. Cuts can
be arbitrarily far apart. Their positions are independent of the walk.
-/
namespace TMChain
open TMMixing TMWindows

universe u
variable {α : Type u}

theorem negatives_add (s : Nat → Bool) (i l : Nat) :
    negatives s (i+l) = negatives s i + negatives (fun j => s (i+j)) l := by
  induction l with
  | zero => simp [negatives]
  | succ l ih =>
    change negatives s (i+l) + (if s (i+l) then 1 else 0) =
      negatives s i + (negatives (fun j => s (i+j)) l + (if s (i+l) then 1 else 0))
    rw [ih, Nat.add_assoc]

/-- Every count up to the total occurs at a cut of the finite schedule. -/
theorem cut (s : Nat → Bool) (n M : Nat) (h : M ≤ negatives s n) :
    ∃ i, i ≤ n ∧ negatives s i = M := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, Nat.le_antisymm (Nat.zero_le _) h⟩
  | succ n ih =>
    by_cases hprev : M ≤ negatives s n
    · obtain ⟨i,hi,he⟩ := ih hprev
      exact ⟨i, by omega, he⟩
    · refine ⟨n+1, Nat.le_refl _, ?_⟩
      rw [negatives] at h ⊢
      split at h <;> split <;> omega

/-- The chain ends at a cut with exactly K*M negative signs. A zero
threshold is permitted, in which case zero-length blocks suffice. -/
theorem blocks_exact (S : Network α) (s : Nat → Bool) (M K n : Nat)
    (w : ∀ i l, M ≤ negatives (fun j => s (i+j)) l → Wide S i (i+l))
    (many : K*M ≤ negatives s n) :
    ∃ j, j ≤ n ∧ negatives s j = K*M ∧ Blocks S 0 K j := by
  induction K with
  | zero => exact ⟨0, Nat.zero_le _, by simp [negatives], Blocks.start⟩
  | succ K ih =>
    rw [Nat.succ_mul] at many ⊢
    obtain ⟨i,hi,ei,chain⟩ := ih (by omega)
    have add := negatives_add s i (n-i)
    rw [Nat.add_sub_of_le hi, ei] at add
    obtain ⟨l,hl,el⟩ := cut (fun j => s (i+j)) (n-i) M (by omega)
    refine ⟨i+l, by omega, ?_, chain.next (w i l (Nat.le_of_eq el.symm))⟩
    rw [negatives_add, ei, el]

theorem blocks (S : Network α) (s : Nat → Bool) (M K n : Nat)
    (w : ∀ i l, M ≤ negatives (fun j => s (i+j)) l → Wide S i (i+l))
    (many : K*M ≤ negatives s n) :
    ∃ j, j ≤ n ∧ Blocks S 0 K j := by
  obtain ⟨j,hj,_,chain⟩ := blocks_exact S s M K n w many
  exact ⟨j,hj,chain⟩

/-- The cap obtained at the last cut persists through the unused tail. -/
theorem mixing_after_negatives {S : Network α} {n D : Nat} (P : Law S n D)
    (s : Nat → Bool) (M : Nat)
    (w : ∀ i l, M ≤ negatives (fun j => s (i+j)) l → Wide S i (i+l))
    (many : (2^size S * size S * size S)*M ≤ negatives s n) :
    ∀ x, size S * P.p n x ≤ 8 * D := by
  obtain ⟨j,hj,chain⟩ := blocks S s M _ n w many
  exact cap_persists P hj (Nat.le_refl _) (mixing P hj chain)

end TMChain
