import TMProduct
import TMConcrete
import TMChain

namespace TMSegment
open TMProduct TMConcrete TMWindows

/-- The outermost matrix is listed first. -/
def segment (ε : ℕ → Bool) (k l : ℕ) := ((List.range l).map (fun i => ε (k+i))).reverse

@[simp] theorem length_segment (ε : ℕ → Bool) (k l : ℕ) : (segment ε k l).length = l := by
  simp [segment]

theorem segment_succ (ε : ℕ → Bool) (k l : ℕ) :
    segment ε k (l+1) = ε (k+l) :: segment ε k l := by
  simp [segment,List.range_succ]

theorem count_segment (ε : ℕ → Bool) (k l : ℕ) :
    (segment ε k l).count true = negatives (fun i => ε (k+i)) l := by
  induction l with
  | zero => simp [segment,negatives]
  | succ l ih => simp [segment_succ, List.count_cons, ih, negatives]

theorem height_eq (b k l : ℕ) : height (X b k) l = X b (k+l) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [height,ih,← Nat.add_assoc,X_succ]

theorem amplitude_eq (b : ℕ) (ε : ℕ → Bool) (k l : ℕ) :
    amplitude (X b k) (L b ε k) (segment ε k l) = L b ε (k+l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [segment_succ,amplitude,ih,length_segment,height_eq,← Nat.add_assoc,L]
    cases h : ε (k+l) <;> simp [TMLiftStep.nextL,sign,sub_eq_add_neg]

end TMSegment
