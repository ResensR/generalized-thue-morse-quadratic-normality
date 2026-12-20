import TMLaw
import TMActual
import TMRows
import TMChain

/-!
The finite diffusion bound in §4.3. A single prescribed sign stream drives
both residue components. All threshold constants are explicit. Rows here
are modulo 2*m = 2^e with e ≥ 4, and matrices are modulo 2*k+1.
-/
noncomputable section
namespace TMDiffusion
open TMMixing TMDouble
variable {m e k : Nat} [NeZero m]

def requirement (e k : Nat) := 2*e+(e+3)*(2^e*(2*k+1)^4)^3

abbrev net (m : Nat) [NeZero m] (k : Nat) (s : Nat → Bool) :=
  mixedNetwork m s (TMActual.perm s k)

theorem wide (s : Nat → Bool) (hm : 2*m=2^e) (he : 4 ≤ e) (i n : Nat)
    (many : requirement e k ≤ TMWindows.negatives (fun j => s (i+j)) n) :
    Wide (net m k s) i (i+n) := by
  refine ⟨by omega,?_⟩
  rintro ⟨r,B⟩ b hb
  obtain ⟨p,hp,hr⟩ := TMRows.lift_row r
  obtain ⟨path,signs,sep⟩ := TMTranslate.interval_reach s e k i n he many p hp B
  have exist := fun z => TMActual.route s i n (path z) (signs z) r p hr B
  let y := fun z => Classical.choose (exist z)
  have spec := fun z => Classical.choose_spec (exist z)
  let f := fun z => (y z, TMTranslate.state k s i B (path z))
  have hinj : Function.Injective f := by
    intro a d h
    have hy : y a=y d := congrArg Prod.fst h
    have hy' := congrArg Subtype.val hy
    have ha : (y a).val = _ := (spec a).1
    have hd : (y d).val = _ := (spec d).1
    rw [ha,hd] at hy'
    have ho : (f a).2 = (f d).2 := congrArg Prod.snd h
    exact sep (Prod.ext (TMRows.residue_eq_of_cast hm hy') ho)
  have hl := TMRows.card_lower (net m k s) b f hinj (fun z => hb _ (spec z).2)
  rw [net, mixed_size, ← TMRows.index_card (k:=k) hm (by omega)]
  exact Nat.mul_le_mul_left _ hl

def rounds (N : Nat) := (2^N*N)*N

theorem law_bound {n D : Nat} (s : Nat → Bool) (hm : 2*m=2^e) (he : 4 ≤ e)
    (law : Law (net m k s) n D)
    (many : rounds (size (net m k s))*requirement e k ≤ TMWindows.negatives s n) :
    ∀ y, size (net m k s)*law.p n y ≤ 8*D := by
  obtain ⟨j,hj,hb⟩ := TMChain.blocks (net m k s) s (requirement e k)
    (rounds (size (net m k s))) n (wide s hm he) many
  exact cap_persists law hj (Nat.le_refl _) (mixing law hj hb)

/-- Number of states at even modulus 2m and odd modulus 2k+1. -/
def states (m k : Nat) := 2*m*m*Fintype.card (TMReach.Target k)

/-- The joint single-atom bound, for any input and output and any fixed
time-dependent schedule. The conclusion counts actual length-n binary
words. Neither a reachability assumption nor a law is supplied by the caller. -/
theorem joint_atom {n : Nat} (s : Nat → Bool) (hm : 2*m=2^e) (he : 4 ≤ e)
    (many : rounds (states m k)*requirement e k ≤ TMWindows.negatives s n)
    (x y : Row m × TMReach.Target k) :
    states m k * TMSelector.count n (fun w =>
      TMLaw.walk (advance s (TMActual.perm s k)) x w = y) ≤ 8*2^n := by
  have size_eq : size (net m k s) = states m k := mixed_size s (TMActual.perm s k)
  have h := law_bound s hm he (TMLaw.mixedLaw s (TMActual.perm s k) x n)
    (by rw [size_eq]; exact many) y
  rw [size_eq] at h
  change states m k * TMLaw.prefixHits (advance s (TMActual.perm s k)) x n n y ≤ _ at h
  simpa only [TMLaw.prefixHits_eq _ _ _ (Nat.le_refl n),Nat.sub_self,Nat.pow_zero,
    Nat.one_mul,TMLaw.hits] using h

end TMDiffusion
