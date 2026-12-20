import TMLowRead

/-!
# Reading a coherent low-side word one digit at a time

An integer w codes l digits starting with its units digit. The residue
representatives may be negative; the argument uses Euclidean quotients.
-/
noncomputable section
namespace TMLowWord
open Finset Filter Topology
open scoped Classical

theorem split {d : ℤ} (hd : 0 < d) (x n : ℤ) :
    x % (d*n) = x%d + d*(x/d%n) := by
  rw [Int.emod_def, Int.emod_def, Int.emod_def, Int.ediv_ediv_of_nonneg hd.le]
  ring

theorem split_iff {d : ℤ} (hd : 0 < d) (x y n : ℤ) :
    x % (d*n) = y % (d*n) ↔ x%d=y%d ∧ x/d%n=y/d%n := by
  constructor
  · intro h
    have h' := congrArg (fun a : ℤ => a%d) h
    simp only [split hd,Int.add_mul_emod_self_left,Int.emod_emod] at h'
    refine ⟨h',?_⟩
    rw [split hd, split hd, h'] at h
    exact mul_left_cancel₀ hd.ne' (add_left_cancel h)
  · rintro ⟨h,h'⟩
    rw [split hd,split hd,h,h']

theorem digits_iff {d : ℤ} (hd : 0 < d) (x y : ℤ) (l : ℕ) :
    x % d^l = y % d^l ↔ ∀ t < l, x/d^t%d=y/d^t%d := by
  induction l generalizing x y with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',split_iff hd,ih]
    constructor
    · rintro ⟨h,h'⟩ t ht
      cases t with
      | zero => simpa using h
      | succ t =>
        have he := h' t (by omega)
        rw [Int.ediv_ediv_of_nonneg hd.le,Int.ediv_ediv_of_nonneg hd.le] at he
        rwa [pow_succ']
    · intro h
      refine ⟨by simpa using h 0 (Nat.succ_pos _),?_⟩
      intro t ht
      rw [Int.ediv_ediv_of_nonneg hd.le,Int.ediv_ediv_of_nonneg hd.le,← pow_succ']
      exact h _ (by omega)

open TMLowRead

variable {b : ℕ}

theorem block_iff (hb : 2 ≤ b) (z : ℕ → ℤ) (hz : Coherent b z)
    (j l w : ℕ) (hw : w < b^l) :
    (z (j+l) / (b:ℤ)^j) % (b:ℤ)^l = (w:ℤ) ↔
      ∀ t < l, z (j+t+1)/(b:ℤ)^(j+t) % (b:ℤ) = ((w/b^t%b:ℕ):ℤ) := by
  have hp : 0 < (b:ℤ) := by omega
  have hw' : (w:ℤ) % (b:ℤ)^l = (w:ℤ) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hw)
  rw [← hw',digits_iff hp]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have he := coherent_block hb z hz (j+t) 1 (j+l) (by omega)
  rw [pow_one] at he
  rw [Int.ediv_ediv_of_nonneg (by positivity),← pow_add,he,
    Int.natCast_emod,Int.natCast_ediv,Nat.cast_pow]

def wordFreq (b : ℕ) (z : ℕ → ℤ) (l w N : ℕ) : ℝ :=
  (((range N).filter (fun j => ∀ t < l,
    z (j+t+1)/(b:ℤ)^(j+t) % (b:ℤ) = ((w/b^t%b:ℕ):ℤ))).card : ℝ) / N

theorem freq_eq (hb : 2 ≤ b) (z : ℕ → ℤ) (hz : Coherent b z)
    (l w : ℕ) (hw : w < b^l) (N : ℕ) :
    freq b z l w N = wordFreq b z l w N := by
  unfold wordFreq freq
  simp [block_iff hb z hz _ l w hw]

end TMLowWord
