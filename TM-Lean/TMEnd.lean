import TMFlow
import TMIrrational

/-! Finite reversed negative tail. Usable rows stay strictly off the
diagonal under either branch. Off-diagonal vanishing for a copy tail
therefore propagates through any finite outer schedule. -/
namespace TMEnd
open TMGeometry TMDiscard TMFlow

theorem off {p : Point} (hp : usable p) : p.1 ≠ p.2 := by
  obtain ⟨a,ha,u,hu,rfl⟩ := hp
  unfold mixed at hu
  change (a:ℤ)*u.1 ≠ (a:ℤ)*u.2
  exact fun h => (show u.1 ≠ u.2 by omega) (mul_left_cancel₀ (by omega : (a:ℤ) ≠ 0) h)

theorem axis (h : ℤ) (hh : h ≠ 0) : usable (h,0) := by
  refine ⟨h.natAbs,by omega,?_⟩
  rcases lt_or_gt_of_ne hh with h'|h'
  · refine ⟨(-1,0),by unfold mixed; decide,?_⟩
    simp [TMError.scale, abs_of_neg h']
  · refine ⟨(1,0),by unfold mixed; decide,?_⟩
    simp [TMError.scale, abs_of_pos h']

theorem finite {b : ℕ} (S : System b) (h : ¬ TMIrrational.Infinite S.s)
    (hz : ∀ t : ℕ, (∀ j : ℕ, S.s (t+j) = false) →
      ∀ p : Point, p.1 ≠ p.2 → S.φ t p = 0) :
    ∀ p : Point, usable p → S.φ 0 p = 0 := by
  unfold TMIrrational.Infinite at h
  obtain ⟨n,hn⟩ := not_forall.mp h
  have tail (j : ℕ) : S.s (n+j) = false := by
    cases he : S.s (n+j)
    · rfl
    · exact False.elim (hn ⟨_,by omega,he⟩)
  have pullback (t d : ℕ) (ht : t+d=n) : ∀ p : Point, usable p → S.φ t p = 0 := by
    induction d generalizing t with
    | zero =>
      rw [Nat.add_zero] at ht
      rw [ht]
      exact fun p hp => hz _ tail p (off hp)
    | succ d ih =>
      intro p hp
      have hh := ih (t+1) (by omega)
      rw [S.step,hh _ (usable_step _ _ hp),hh _ (usable_step _ _ hp),add_zero,zero_div]
  exact pullback 0 n (by omega)

end TMEnd
