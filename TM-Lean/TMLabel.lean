import TMJoint

/-!
# A concrete finite palette and translation by an arbitrary SL₂ prefix

The palette includes all scalars and all four-tuples of odd residues.
It therefore does not require the cardinality formula for SL₂.
-/

namespace TMLabel
open Lean.Grind TMAlgebra TMShear TMJoint
local infixl:70 " ⊙ " => TMAlgebra.mul

private def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

private theorem length_pairs {α β : Type} (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem mem_pairs {α β : Type} {xs : List α} {ys : List β}
    {x : α} {y : β} (h : x ∈ xs) (g : y ∈ ys) : (x,y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨y,g,rfl⟩⟩

private def matrices (k : Nat) : List (OddMat k) :=
  let entries := List.finRange (2*k+1)
  let rows := pairs entries entries
  (pairs rows rows).map (fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩)

def labels (e k : Nat) : List (UnitSpace e × OddMat k) :=
  pairs (List.finRange (2^e)) (matrices k)

theorem labels_length (e k : Nat) : (labels e k).length = 2^e*(2*k+1)^4 := by
  simp only [labels, matrices, List.length_map, length_pairs, List.length_finRange]
  grind

theorem cover (e k : Nat) (a : UnitSpace e × OddMat k) : a ∈ labels e k := by
  obtain ⟨u,⟨a,b,c,d⟩⟩ := a
  exact mem_pairs (List.mem_finRange u) (List.mem_map.mpr
    ⟨((a,b),(c,d)), mem_pairs (mem_pairs (List.mem_finRange a) (List.mem_finRange b))
      (mem_pairs (List.mem_finRange c) (List.mem_finRange d)), rfl⟩)

variable {k : Nat}

/-- Right translation from an arbitrary determinant-one prefix. -/
theorem translate (P T : OddMat k) (hp : det P = 1) (ht : det T = 1) :
    ∃ X : OddMat k, det X = 1 ∧ P ⊙ X = T := by
  refine ⟨TMNormalize.adj P ⊙ T, ?_, ?_⟩
  · rw [det_mul, ht, Semiring.mul_one]
    simp only [TMNormalize.adj,det] at *
    grind
  · cases T
    simp only [TMNormalize.adj,TMAlgebra.mul,Mat.mk.injEq,det] at *
    grind

theorem from_prefix (k : Nat) (w : TMGeometry.Word) (T : OddMat k) (ht : det T = 1) :
    ∃ X : OddMat k, det X = 1 ∧ TMNormalize.normalized k w ⊙ X = T :=
  translate _ _ (TMNormalize.normalized_det k w) ht

private theorem assoc (X Y Z : OddMat k) : (X ⊙ Y) ⊙ Z = X ⊙ (Y ⊙ Z) := by
  simp only [TMAlgebra.mul, Mat.mk.injEq]
  grind

private theorem right_one (X : OddMat k) : X ⊙ I = X := by
  cases X
  simp only [I, TMAlgebra.mul, Mat.mk.injEq]
  grind

open TMNormalize

/-- Translating back into the unnormalized product requires matching the
determinant of the reference frame for the *entire* final sign schedule. -/
theorem raw_target (k : Nat) (w : TMGeometry.Word) (ss : List Bool)
    (T : OddMat k) (ht : det T = det (H k ss)) :
    ∃ X : OddMat k, det X = 1 ∧ (normalized k w ⊙ X) ⊙ H k ss = T := by
  have h : det (T ⊙ D k ss) = 1 := by
    rw [det_mul,ht,←det_mul,(reference_inverse k ss).1]
    simp only [I,det]
    grind
  obtain ⟨X,hX,hY⟩ := from_prefix k w _ h
  refine ⟨X,hX,?_⟩
  rw [hY,assoc,(reference_inverse k ss).2,right_one]

open TMGeometry
attribute [local instance] Semiring.natCast Ring.intCast

theorem unnormalize (k : Nat) (w : Word) :
    normalized k w ⊙ H k (w.map Prod.fst) = G k w := by
  rw [normalized,assoc,(reference_inverse k _).2,right_one]

/-- Simultaneous reachability in the original coordinates. The determinant
condition is necessary by same_det and sufficient under the stated repeated
window hypotheses. The scalar and matrix conclusions share the SAME word. -/
theorem raw_reach (e k : Nat) (he : 4 ≤ e) (ss : List Bool)
    (r : Chunk) (hr : e ≤ r.2.length) (hg : TMScalar.good (r.1::r.2))
    (pre : Word) (cs : List Chunk)
    (hc : ready (first (e:=e) r) (second r)
      (TMNormalize.label k ss true) (TMNormalize.label k (ss++[true]) r.1)
      (pre.map Prod.fst) cs)
    (hlen : 2^e*(2*k+1)^4 ≤ cs.length)
    (p : Point) (u : Int) (ha : TMScalar.axis e p u) (hu : u%2=1)
    (i : Nat) (hi : i < 2^(e-3)) (T : OddMat k)
    (ht : det T = det (H k (pre.map Prod.fst ++ cs.flatMap signs))) :
    ∃ w : Word, w.map Prod.fst = cs.flatMap signs ∧
      G k (pre++w) = T ∧
      ∃ y : Int, TMScalar.axis e (forwards w p) y ∧
           (y : UnitSpace e) = first r ^ i * (u : UnitSpace e) := by
  obtain ⟨X,hX,hT⟩ := raw_target k pre _ T ht
  obtain ⟨w,hw,hN,hY⟩ := full_reach e k he ss r hr hg pre cs hc hlen p u ha hu i hi X hX
  refine ⟨w,hw,?_,hY⟩
  rw [← unnormalize, List.map_append,hw,hN,hT]

end TMLabel
