import TMTagMass
import TMRowCap

/-!
§6.2. A vertical sum resonance just after a complement is uniformly rare.
The proof is finite. Project through a fixed outer segment. For each of
the four first choices at most one continuation can hit, except for a
bounded list of rational tags. The tag cost vanishes by the atom bound.
-/
noncomputable section
namespace TMResonance
open Finset TMTag TMPhysical TMCopies TMRowCap TMAligned TMEnergyMix TMSelector
open scoped Classical

theorem split (b : ℕ) (ε : ℕ → Bool) (k l : ℕ) (h : ℤ) (δ : ℝ) :
    resonantCount b ε (k+l) h δ =
      ∑ i ∈ Icc 1 (2^k), TMSelector.count l (fun w =>
        ‖phase (theta b ε (k+l) (i+offset k w) h h) - 1‖ < δ) := by
  let P := fun j => ‖phase (theta b ε (k+l) j h h) - 1‖ < δ
  have he : resonantCount b ε (k+l) h δ =
      ∑ i ∈ Icc 1 (2^(k+l)), indicator (P i) := by
    rw [icc,sum_Ico_eq_sum_range]
    simp [resonantCount,P,indicator,Nat.add_comm 1]
  rw [he,mixture k l (fun i => indicator (P i))]
  unfold TMSelector.count
  rw [sum_total]

theorem count_bound {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k l : ℕ)
    (hl : 2 ≤ l) (last : ε (k+l-1) = true)
    (h : ℤ) (hh : h ≠ 0) (R : ℕ) (hr : 0 < R) (δ : ℝ)
    (cap : ∀ i, ‖phase (theta b ε (k+l) i h h)-1‖ < δ →
      small R (modulus b (k+l)) (dot (h,h) (point b ε (k+l) i)) 1) :
    resonantCount b ε (k+l) h δ ≤
      2^k * 4 + 2^l * (3*R + ∑ i ∈ Icc 1 (2^k), indicator
        (∃ z ∈ tags (A l h), tagged R (modulus b k) (E l h) z (point b ε k i))) := by
  let Q := fun i => ∃ z ∈ tags (A l h), tagged R (modulus b k) (E l h) z (point b ε k i)
  rw [split]
  calc
    _ ≤ ∑ i ∈ Icc 1 (2^k), (4+2^l*(indicator (i<3*R)+indicator (Q i))) := by
      apply sum_le_sum
      intro i hi
      by_cases he : i < 3*R ∨ Q i
      · apply le_trans (TMEquation11.count_all _ _)
        have h₁ : 1 ≤ indicator (i<3*R)+indicator (Q i) := by
          rcases he with he|he
          · rw [indicator_of_true he]; omega
          · rw [indicator_of_true he]; omega
        exact (Nat.le_mul_of_pos_right _ h₁).trans (Nat.le_add_left _ _)
      · push Not at he
        apply le_trans _ (Nat.le_add_right _ _)
        apply le_trans _ (at_most_four hb ε k l hl last h hh (mem_Icc.mp hi).2 hr (by omega) he.2)
        apply TMSelector.count_mono
        intro w _ hw
        exact cap _ hw
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,Nat.card_Icc,← mul_sum,sum_add_distrib,smul_eq_mul]
      simp only [Nat.add_sub_cancel]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (TMShared.edge R (2^k)) _)) _

theorem budget {T R P M S C : ℕ}
    (hS : 12*T ≤ S) (hR : 3*T*(3*R) ≤ M) (hP : 3*T*P ≤ M)
    (hC : C ≤ M*4 + S*(3*R+P)) : T*C ≤ M*S := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  apply le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left T hC))
  calc
    _ = M*(12*T)+S*(3*T*(3*R))+S*(3*T*P) := by ring
    _ ≤ M*S+S*M+S*M := Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left M hS) (Nat.mul_le_mul_left S hR))
      (Nat.mul_le_mul_left S hP)
    _ = _ := by ring

theorem sparse {b : ℕ} (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (h : ℤ) (hh : h ≠ 0) (T : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K, ε (k-1) = true →
      T * resonantCount b ε k h δ ≤ 2^k := by
  let l := 12*T+2
  have hl : 2 ≤ l := by unfold l; omega
  have hS : 12*T ≤ 2^l := (show 12*T ≤ l by unfold l; omega).trans Nat.lt_two_pow_self.le
  obtain ⟨R,k₀,hr,hm⟩ := TMTagMass.mass hb K hc hK (A l h) (E l h) (3*T)
  obtain ⟨δ,hδ,cap⟩ := TMNearPhase.detect_small R hr
  refine ⟨δ,hδ,k₀+3*T*(3*R)+l,?_⟩
  intro n hn ε hε last
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show l ≤ n by omega)
  have hR : 3*T*(3*R) ≤ 2^k := le_trans (by omega : 3*T*(3*R) ≤ k) Nat.lt_two_pow_self.le
  rw [pow_add]
  exact budget hS hR (hm k (by omega) ε hε)
    (count_bound hb ε k l hl last h hh R hr δ (fun i => cap hb ε (k+l) i h h))

end TMResonance
