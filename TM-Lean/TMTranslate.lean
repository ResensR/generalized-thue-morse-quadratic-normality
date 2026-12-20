import TMReach

/-!
# Joint reachability on a translated time interval

A segment uses its own normalized product. Conjugation by the all-A
frame at entry converts it to the original time-dependent coordinates.
-/
namespace TMTranslate

open TMGeometry TMJoint TMNormalize TMReach TMShear Lean.Grind
local infixl:70 " ⊙ " => TMAlgebra.mul

def step (k : Nat) (s : Nat → Bool) (i : Nat) (c : Bool) (B : Target k) : Target k :=
  ⟨if c then B.val ⊙ label k ((List.range i).map s) (s i) else B.val,by
    cases c
    · exact B.property
    · exact (label_permutation k ((List.range i).map s) (s i) B.val).2.2.trans B.property⟩

variable {k : Nat}

private theorem assoc (X Y Z : OddMat k) : (X ⊙ Y) ⊙ Z = X ⊙ (Y ⊙ Z) := by
  simp only [TMAlgebra.mul, TMAlgebra.Mat.mk.injEq]
  grind

private theorem left_one (X : OddMat k) : TMAlgebra.I ⊙ X = X := by
  cases X
  simp only [TMAlgebra.I, TMAlgebra.mul, TMAlgebra.Mat.mk.injEq]
  grind

private theorem right_one (X : OddMat k) : X ⊙ TMAlgebra.I = X := by
  cases X
  simp only [TMAlgebra.I, TMAlgebra.mul, TMAlgebra.Mat.mk.injEq]
  grind

def state (k : Nat) (s : Nat → Bool) (i : Nat) (B : Target k) (w : Word) : Target k :=
  let ss := (List.range i).map s
  ⟨B.val ⊙ H k ss ⊙ normalized k w ⊙ D k ss,by
    rw [det_mul,det_mul,det_mul,B.property,normalized_det,Semiring.one_mul,
      Semiring.mul_one,←det_mul,(reference_inverse k ss).1]
    simp only [TMAlgebra.I,TMShear.det]
    grind⟩

private theorem H_cat (k : Nat) (ss tt : List Bool) :
    H k (ss++tt) = H k ss ⊙ H k tt := by
  induction ss with
  | nil => rw [List.nil_append,H,left_one]
  | cons a ss ih => rw [List.cons_append,H,H,ih,assoc]

private theorem D_cat (k : Nat) (ss tt : List Bool) :
    D k (ss++tt) = D k tt ⊙ D k ss := by
  induction ss with
  | nil => rw [List.nil_append,D,right_one]
  | cons a ss ih => rw [List.cons_append,D,D,ih,assoc]

private theorem cat_label (k : Nat) (ss tt : List Bool) (b : Bool) :
    label k (ss++tt) b = H k ss ⊙ label k tt b ⊙ D k ss := by
  simp only [label,H_cat,D_cat,assoc]

theorem state_nil (k : Nat) (s : Nat → Bool) (i : Nat) (B : Target k) :
    state k s i B [] = B := by
  apply Subtype.ext
  have hz : normalized k [] = TMAlgebra.I := by
    rw [normalized,List.map_nil,D,right_one]
    simp only [G,TMCompat.matrices,reduce,TMAlgebra.I,Ring.intCast_zero,Ring.intCast_one]
  simp only [state,hz,right_one]
  rw [assoc,(reference_inverse _ _).1,right_one]

theorem state_append (k : Nat) (s : Nat → Bool) (i : Nat) (B : Target k) (w : Word)
    (c : Bool) (h : w.map Prod.fst = (List.range' i w.length).map s) :
    state k s i B (w++[(s (i+w.length),c)]) = step k s (i+w.length) c (state k s i B w) := by
  have hs : (List.range (i+w.length)).map s = (List.range i).map s ++ w.map Prod.fst := by
    rw [h,List.range_add,List.range'_eq_map_range,List.map_append]
  apply Subtype.ext
  cases c
  · simp [state,step,normalized_step]
  · simp only [state,step,normalized_step,ite_true,hs,cat_label]
    rw [←assoc (_ ⊙ _ ⊙ _ ⊙ _) (_ ⊙ _) (D _ _),←assoc (_ ⊙ _ ⊙ _ ⊙ _),
        assoc (_ ⊙ _ ⊙ _) (D _ _) (H _ _),(reference_inverse _ _).2,right_one,assoc _ (normalized _ _)]

private theorem left_inverse (B : Target k) : adj B.val ⊙ B.val = TMAlgebra.I := by
  have h := B.property
  simp only [TMAlgebra.mul,adj,TMAlgebra.I,TMAlgebra.Mat.mk.injEq,TMShear.det] at *
  grind

private theorem undo (B : Target k) (ss : List Bool) (X : OddMat k) :
    D k ss ⊙ (adj B.val ⊙ (B.val ⊙ H k ss ⊙ X ⊙ D k ss)) ⊙ H k ss = X := by
  simp only [assoc, (reference_inverse k ss).2,right_one]
  rw [←assoc (adj B.val),left_inverse,left_one,←assoc (D k ss),(reference_inverse k ss).2,left_one]

theorem recover (k : Nat) (s : Nat → Bool) (i : Nat) (B : Target k) (w v : Word)
    (h : state k s i B w = state k s i B v) :
    normalized k w = normalized k v := by
  let ss := (List.range i).map s
  have hv := congrArg (fun T : Target k => D k ss ⊙ (adj B.val ⊙ T.val) ⊙ H k ss) h
  simp only [state,ss,undo] at hv
  exact hv

/-- The translated products, together with the row residues, give the
same lower bound on the size of their support at every starting time. -/
theorem interval_reach (s : Nat → Bool) (e k i n : Nat) (he : 4 ≤ e)
    (many : 2*e+(e+3)*(2^e*(2*k+1)^4)^3 ≤ TMWindows.negatives (fun j => s (i+j)) n)
    (p : Point) (hp : mixed p) (B : Target k) :
    ∃ path : Index e k → Word,
      (∀ z, (path z).map Prod.fst = (List.range' i n).map s) ∧
      Function.Injective (fun z => (TMFan.residue e (forwards (path z) p), state k s i B (path z))) := by
  obtain ⟨path,hs,hinj⟩ := joint_reach (fun j => s (i+j)) e k n he many p hp
  refine ⟨path,fun z => ?_,?_⟩
  · rw [(hs z).1,List.range'_eq_map_range,List.map_map]
    rfl
  · intro a b h
    apply hinj
    have hf := congrArg Prod.fst h
    exact Prod.ext hf (recover k s i B (path a) (path b) (congrArg Prod.snd h))

end TMTranslate
