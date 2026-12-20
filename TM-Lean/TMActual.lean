import TMReach
import TMTranslate
import TMDouble

/-!
# A single route for both components of the actual dynamics

The odd component uses the all-A frame at absolute time t. The even
component is obtained by reducing the row over the integers at every
step. Branches are read from left to right on both components.
-/

namespace TMActual
open TMReach TMGeometry TMJoint TMNormalize TMDouble TMMixing
local infixl:70 " ⊙ " => TMAlgebra.mul

noncomputable section

instance targetFintype (k : Nat) : Fintype (Target k) :=
  Fintype.ofInjective
    (fun X : Target k => (X.val.a,X.val.b,X.val.c,X.val.d)) (by
      rintro ⟨⟨a,b,c,d⟩,_⟩ ⟨⟨a',b',c',d'⟩,_⟩ h
      apply Subtype.ext
      simpa only [Prod.mk.injEq,TMAlgebra.Mat.mk.injEq] using h)

theorem injective_step (s : Nat → Bool) (k t : Nat) (b : Bool) :
    Function.Injective (TMTranslate.step k s t b) := by
  cases b
  · exact fun _ _ h => h
  · intro X Y h
    have hh : X.val ⊙ label k ((List.range t).map s) (s t) =
        Y.val ⊙ label k ((List.range t).map s) (s t) := congrArg Subtype.val h
    apply Subtype.ext
    rw [← (label_permutation k ((List.range t).map s) (s t) X.val).1,
        hh,(label_permutation k ((List.range t).map s) (s t) Y.val).1]

def perm (s : Nat → Bool) (k t : Nat) (b : Bool) : Equiv.Perm (Target k) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injective_step s k t b))

@[simp] theorem perm_apply (s : Nat → Bool) (k t : Nat) (b : Bool) (B : Target k) :
    perm s k t b B = TMTranslate.step k s t b B := rfl

theorem perm_val (s : Nat → Bool) (k t : Nat) (b : Bool) (B : Target k) :
    (perm s k t b B).val =
      if b then B.val ⊙ label k ((List.range t).map s) (s t) else B.val := rfl

variable {m k : Nat}

theorem update_cast (r : Row m) (p : Point)
    (hr : r.val = ((p.1 : ZMod (2*m)), (p.2 : ZMod (2*m)))) (u b : Bool) :
    (TMDouble.update u r b).val =
      (((rowStep u b p).1 : ZMod (2*m)), ((rowStep u b p).2 : ZMod (2*m))) := by
  cases u <;> cases b <;>
    simp [TMDouble.update,hr,twice,rowStep,coeff,two_mul]

variable [NeZero m]

private theorem route_aux (s : Nat → Bool) (i : Nat) (w : Word)
    (h : w.map Prod.fst = (List.range' i w.length).map s)
    (r : Row m) (p : Point) (hr : r.val = ((p.1 : ZMod (2*m)), (p.2 : ZMod (2*m))))
    (B : Target k) :
    ∃ y : Row m, y.val =
        (((forwards w p).1 : ZMod (2*m)), ((forwards w p).2 : ZMod (2*m))) ∧
      Route (mixedNetwork m s (perm s k)) i (r,B) (i+w.length)
        (y, TMTranslate.state k s i B w) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨r,hr,?_⟩
    rw [TMTranslate.state_nil]
    exact Route.start
  | append_singleton w a ih =>
    obtain ⟨u,b⟩ := a
    simp only [List.length_append,List.length_cons,List.length_nil,List.range'_1_concat,
      List.map_append,List.map_cons,List.map_nil] at h
    obtain ⟨hw,hu⟩ := List.append_inj h (by simp)
    have he : u = s (i+w.length) := (List.cons.inj hu).1
    subst u
    obtain ⟨y,hy,rt⟩ := ih hw
    refine ⟨TMDouble.update (s (i+w.length)) y b,?_,?_⟩
    · simpa only [forwards,List.reverse_append,List.reverse_singleton,
        List.singleton_append,rows] using update_cast y _ hy (s (i+w.length)) b
    · rw [TMTranslate.state_append k s i B w b hw,
          List.length_append, List.length_singleton, ← Nat.add_assoc]
      exact mixed_route s (perm s k) rt b

/-- A word with the prescribed signs on [i,i+n) produces an actual
route, including the time-dependent odd-part normalization. -/
theorem route (s : Nat → Bool) (i n : Nat) (w : Word)
    (h : w.map Prod.fst = (List.range' i n).map s)
    (r : Row m) (p : Point) (hr : r.val = ((p.1 : ZMod (2*m)), (p.2 : ZMod (2*m))))
    (B : Target k) :
    ∃ y : Row m, y.val =
        (((forwards w p).1 : ZMod (2*m)), ((forwards w p).2 : ZMod (2*m))) ∧
      Route (mixedNetwork m s (perm s k)) i (r,B) (i+n)
        (y, TMTranslate.state k s i B w) := by
  have hn : w.length = n := by simpa using congrArg List.length h
  subst n
  exact route_aux s i w h r p hr B

end
end TMActual
