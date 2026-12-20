import TMCollision
import TMDilate

/-! Passage from the lifted estimates to a raw path with arbitrary positive
common denominator m. All pathwise conditions are local forward relations.
There is no prefix, rounding, independence or backward trajectory hypothesis. -/
namespace TMRaw
open TMSelector TMPositiveRun TMKernel TMCrossing TMOrbit TMLevels TMDilate
open TMError (norm LocalBound add)

/-- A suffix observation sequence, with local errors on negative steps. -/
def Local (s : Word) (m d : Nat) (X : Obs) : Prop :=
  ∀ w : Word, w.length=s.length → ∃ δ, Dynamics m s w X δ ∧ LocalBound (s.zip w) δ d

/-- The actual terminal observation (outer index 0) lies within
2^(-(V+4)) of zero, coordinatewise modulo 1. -/
def collide (m V : Nat) (X : Obs) (w : Word) : Prop :=
  ∃ e : Col, Div m (add (X 0 w) e) ∧ 2^(V+4) * norm e ≤ m

theorem collision {s : Word} {m V d : Nat} {X : Obs}
    (hm : 0 < m) (h : Local s m d X)
    (small : 2^(grade V (16*V) (level s s.length)+5) * (level s s.length*d) ≤ m)
    (far : ¬ TMTerminal.clustered s (D s V m) V (16*V) (obs s V X)) :
    2^(V+1) * count s.length (collide m V X) ≤ (16*V+42)*2^s.length := by
  have modl : TMCollision.model s ((K s V : Int)*m) (obs s V X) (K s V * d) := by
    intro w hw
    obtain ⟨δ,hδ,hb⟩ := h w hw
    exact ⟨_,dynamics V hδ,local_bound V hb,fun i _ => scale_div s V (δ i)⟩
  have hs := TMCollision.finite_collision (grid s V hm) (D_pos s V hm)
    modl ((budget_iff s V m d).mpr small) far
  apply Nat.le_trans _ hs
  apply Nat.mul_le_mul_left
  apply count_mono
  rintro w _ ⟨e,hz,he⟩
  have hz' : Div m (add (observed X w 0) e) := by simpa [observed] using hz
  exact ⟨_,scale_div s V e,zero s V hz',(initial_iff s V m e).mpr he⟩

theorem eventually_small {n N V d m : Nat}
    (hn : n ≤ N) (hl : 32*(V+1) ≤ N) (hδ : 2^(2*N)*d ≤ m) :
    2^(grade V (16*V) n+5) * (n*d) ≤ m := by
  have h : n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ a ih =>
      have hh := ih (by omega)
      rw [Nat.pow_succ]
      have : 0 < 2^a := Nat.pow_pos (by decide)
      omega
  have hb : grade V (16*V) n+5+n ≤ 2*N := by unfold grade TMBudget.rise; omega
  rw [← Nat.mul_assoc]
  apply Nat.le_trans _ hδ
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) hb

end TMRaw
