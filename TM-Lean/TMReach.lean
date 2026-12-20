import TMExtract
import TMFan
import TMJoint
/-!
After reaching the vertical axis, prescribe an arbitrary direction and odd
target on the very same path. The direction fixes the entire suffix. Pull
the odd target backwards along it, using the normalized permutation.
-/
namespace TMReach
open TMGeometry TMJoint TMNormalize
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
local infixl:70 " ⊙ " => TMAlgebra.mul
variable {k e : Nat}

theorem pullback (ss : List Bool) (suffix : Word) (X : OddMat k)
    (hx : TMShear.det X = 1) :
    ∃ Y : OddMat k, TMShear.det Y=1 ∧ ∀ w : Word, w.map Prod.fst = ss →
      normalized k w = Y → normalized k (w++suffix) = X := by
  induction suffix generalizing ss with
  | nil => exact ⟨X,hx,fun w _ hw => by simpa using hw⟩
  | cons a l ih =>
    obtain ⟨s,b⟩ := a
    obtain ⟨Y,hY,ok⟩ := ih (ss++[s])
    have finish (w : Word) (hs : w.map Prod.fst = ss)
        (hp : normalized k (w++[(s,b)]) = Y) :
        normalized k (w++(s,b)::l) = X := by
      have hu := ok (w++[(s,b)]) (by simp [hs]) hp
      simpa using hu
    cases b with
    | false =>
      exact ⟨Y,hY,fun w hs hw => finish w hs (by simp [normalized_step,hw])⟩
    | true =>
      let Z := Y ⊙ adj (label k ss s)
      have eq : Z ⊙ label k ss s = Y := (label_permutation k ss s Y).2.1
      have hz := (label_permutation k ss s Z).2.2
      rw [eq,hY] at hz
      exact ⟨Z,hz.symm,fun w hs hw => finish w hs (by simp [normalized_step,hs,hw,eq])⟩

abbrev Target (k : Nat) := {X : OddMat k // TMShear.det X = 1}
abbrev Index (e k : Nat) := Fin (2^(e-3)) × Fin (2^e) × Target k

def output (e k : Nat) (p : Point) (w : Word) :=
  (TMFan.residue e (forwards w p), normalized k w)

/-- An injection into outputs together with the actual branch paths.
The last factor can be freely prescribed. -/
def Wide (e k : Nat) (ss : List Bool) (p : Point) : Prop :=
  ∃ path : Index e k → Word,
    (∀ z, (path z).map Prod.fst=ss ∧ normalized k (path z)=z.2.2.val) ∧
    Function.Injective (fun z => output e k p (path z))

theorem complete (p : Point) (ss tail : List Bool) (ht : tail.length=e)
    (f : Nat → UnitSpace e)
    (sep : ∀ i j, i < j → j < 2^(e-3) → f i ≠ f j)
    (reach : ∀ i, i < 2^(e-3) → ∀ X : OddMat k, TMShear.det X = 1 →
      ∃ w : Word, w.map Prod.fst = ss ∧ normalized k w = X ∧
      ∃ y : Int, TMScalar.axis e (forwards w p) y ∧
        (y : UnitSpace e) = f i ∧ y%2 = 1) : Wide e k (ss++tail) p := by
  let dir (z : Index e k) := block tail.reverse z.2.1.val
  have eq : tail.reverse.length = e := by simp [ht]
  have build (z : Index e k) : ∃ w : Word,
      (w.map Prod.fst = ss++tail ∧ normalized k w = z.2.2.val) ∧
      ∃ q y, TMScalar.axis e q y ∧ (y : UnitSpace e) = f z.1.val ∧ y%2=1 ∧
        forwards w p = rows (dir z) q := by
    obtain ⟨Y,hy,hb⟩ := pullback ss (dir z).reverse _ z.2.2.property
    obtain ⟨w,hw,hv,y,ha,hf,ho⟩ := reach _ z.1.isLt Y hy
    refine ⟨w++(dir z).reverse,⟨?_,hb w hw hv⟩,forwards w p,y,ha,hf,ho,?_⟩
    · simp [hw,List.map_reverse,dir,TMFan.block_signs]
    · simp [forwards,List.reverse_append,TMCompat.rows_append]
  let path := fun z => Classical.choose (build z)
  have spec := fun z => Classical.choose_spec (build z)
  refine ⟨path,fun z => (spec z).1,?_⟩
  intro a b h
  have ha := (spec a).1.2
  have hb := (spec b).1.2
  change output e k p (path a) = output e k p (path b) at h
  have hx : a.2.2 = b.2.2 := Subtype.ext (ha.symm.trans ((congrArg Prod.snd h).trans hb))
  obtain ⟨q,y,hq,fy,oy,ya⟩ := (spec a).2
  obtain ⟨r,z,hr,fz,oz,zb⟩ := (spec b).2
  have hh : TMFan.residue e (forwards (path a) p) = TMFan.residue e (forwards (path b) p) :=
    congrArg Prod.fst h
  change forwards (path a) p = _ at ya
  change forwards (path b) p = _ at zb
  rw [ya,zb] at hh
  have test := TMFan.fan_iff tail.reverse a.2.1.val b.2.1.val
    (eq.symm ▸ hq : TMScalar.axis tail.reverse.length q y)
    (eq.symm ▸ hr : TMScalar.axis tail.reverse.length r z) oy oz
  rw [eq] at test
  obtain ⟨hd,hs⟩ := test.mp hh
  have fd : a.2.1=b.2.1 := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero] at hd
    have hlt (i : Fin (2^e)) : (i.val : Int) < (2:Int)^e := by
      simpa using (Int.ofNat_lt.mpr i.isLt)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (hlt a.2.1),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (hlt b.2.1)] at hd
    exact Fin.ext (by omega)
  have fe : f a.1.val = f b.1.val := by
    rw [← fy,← fz]
    apply Fin.ext
    rw [Lean.Grind.Fin.val_intCast,Lean.Grind.Fin.val_intCast,Int.natCast_pow]
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero] at hs
    exact congrArg Int.toNat hs
  refine Prod.ext (Fin.ext ?_) (Prod.ext fd hx)
  by_cases h₁ : a.1.val < b.1.val
  · exact False.elim (sep _ _ h₁ b.1.isLt fe)
  by_cases h₂ : b.1.val < a.1.val
  · exact False.elim (sep _ _ h₂ a.1.isLt fe.symm)
  omega

/-- At least 2^(e-3) · 2^e · |SL₂(ℤ/(2k+1))| distinct outputs
in the product state space, witnessed by actual paths with these signs.
No assumption on gaps or window placement. -/
theorem joint_reach (s : Nat → Bool) (e k n : Nat) (he : 4 ≤ e)
    (many : 2*e+(e+3)*(2^e*(2*k+1)^4)^3 ≤ TMWindows.negatives s n)
    (p : Point) (hp : mixed p) :
    Wide e k ((List.range n).map s) p := by
  obtain ⟨ss,tail,f,hss,ht,sep,reach⟩ := TMExtract.axis_reach s e k n he many p hp
  rw [hss]
  exact complete p ss tail ht f sep reach
end TMReach
