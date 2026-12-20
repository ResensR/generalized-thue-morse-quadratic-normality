import TMOrbit
import TMTerminal
import TMPrefix

/-!
§5.2, combined finite estimate. The observations X may be arbitrary
suffix functions. When only the negative steps have a local error, we
prove a count with a constant independent of the gaps and of word length.
The exclusion of a terminal grid neighbourhood is deterministic.
-/
namespace TMCollision
open TMSelector TMBudget TMPositiveRun TMCrossing TMKernel TMLevels TMOrbit TMTerminal TMPrefix
open TMError (norm add LocalBound adj)

def model (s : Word) (N : Int) (X : Obs) (d : Nat) : Prop :=
  ∀ w : Word, w.length=s.length → ∃ δ, Dynamics N s w X δ ∧
    LocalBound (s.zip w) δ d ∧ ∀ i, i<s.length → Div ((2:Int)^s.length) (δ i)

def closeOutput (s : Word) (N : Int) (X : Obs) (D : Nat → Nat) (V : Nat) : Ev :=
  fun w => ∃ e, Div ((2:Int)^s.length) e ∧ Div N (add (observed X w 0) e) ∧
    8 * norm e ≤ D V

theorem prefix_budget {V i t r : Nat} {D : Nat → Nat} {N : Int} {s : Word}
    (g : Grid N D (grade V (16*V) s.length))
    (hr : r = rise (16*V) t) (ht : t ≤ s.length)
    {A u : Nat} (ha : 2^r*A ≤ 2^i) (he : 8*u ≤ D V) :
    8 * (A*u) ≤ 2^i * D (V+r) := by
  have hl : V+r ≤ grade V (16*V) s.length := by rw [hr]; exact grade_mono _ _ ht
  have e := grid_scale g (by omega : V ≤ V+r) hl
  rw [show V+r-V=r by omega] at e
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left A he)
  rw [e, ← Nat.mul_assoc, Nat.mul_comm A]
  exact Nat.mul_le_mul_right _ ha

theorem good_close {s w : Word} {N : Int} {D : Nat → Nat} {X : Obs} {V d : Nat}
    (g : Grid N D (grade V (16*V) s.length)) (hm : model s N X d)
    (budget : 16 * (level s s.length*d) ≤ D (grade V (16*V) (level s s.length)))
    (far : ¬ clustered s D V (16*V) X)
    (hw : w.length=s.length) (he : closeOutput s N X D V w) (good : ¬Bad s V w) :
    runaway s N D V (16*V) X w ∨ terminal s D V X w := by
  obtain ⟨e,he₀,hzero,hsmall⟩ := he
  obtain ⟨δ,hd,hl,hδ⟩ := hm w hw
  obtain ⟨E,_,_,hy,near⟩ := corrected_orbit hw hd hl he₀ hδ hzero
  apply split_orbit g hw _ hy _ far
  intro i hi
  have le := level_le s i
  have u := grade_mono V (16*V) le
  have hN := level_mono s hi
  have ha : 2^(rise (16*V) (level s i))*adj ((s.zip w).take i) ≤ 2^i :=
    Nat.le_of_not_lt (fun bad => good ⟨i,hi,bad⟩)
  apply near _ _ _ hi (g.pos _ u) (g.den _ u).symm
  · rw [Int.natAbs_natCast]
    exact prefix_budget g rfl le ha hsmall
  · rw [Int.natAbs_natCast, TMError.negatives, List.map_take, List.map_fst_zip (by omega)]
    have bl := Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right d hN)) budget
    apply Nat.le_trans bl
    rw [grid_scale g (grade_mono V (16*V) hN) (grade_mono V (16*V) (level_le s s.length))]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem finite_collision {s : Word} {N : Int} {D : Nat → Nat} {X : Obs} {V d : Nat}
    (g : Grid N D (grade V (16*V) s.length)) (pos : ∀ k, 0 < (D k : Int))
    (hm : model s N X d)
    (budget : 16 * (level s s.length*d) ≤ D (grade V (16*V) (level s s.length)))
    (far : ¬ clustered s D V (16*V) X) :
    2^(V+1) * count s.length (closeOutput s N X D V) ≤ (16*V+42)*2^s.length := by
  have hc : UniformCopy s N X := by
    intro w hw
    obtain ⟨δ,hd,hl,_⟩ := hm w hw
    exact sum_doubles hw hd hl
  have hb : 2^(V+1) * count s.length (Bad s V) ≤ 8 * 2^s.length := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    have := bad_bound s V
    omega
  rw [show 16*V+42=8+(16*V+34) by omega, Nat.add_mul 8]
  apply union_cover _ hb (crossing_total g pos hc)
  intro w hw he
  by_cases h : Bad s V w
  · exact .inl h
  · exact .inr (good_close g hm budget far hw he h)
end TMCollision
