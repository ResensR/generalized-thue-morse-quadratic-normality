import TMDilate
import TMTerminal

/-!
# Removing the common denominator in the deterministic exception

The terminal point on the dilated lattice lies near a *fixed* grid of
depth V, with precision improving by r further bits. The witness p below
is an unrestricted integer vector, allowing for arbitrary wrap-around in
either coordinate. The estimate is entirely in the original input units.
-/

namespace TMFine
open TMSelector TMKernel TMPositiveRun TMCrossing TMLevels TMTerminal TMBudget
open TMDilate (D K obs)
open TMError (norm sub)

def closeGrid (V r m : Nat) (x : Col) : Prop :=
  ∃ p : Col, 2^(r+3) * norm (sub (TMError.scale ((2:Int)^V) x)
    (TMError.scale (m:Int) p)) < m

private theorem near_norm {x u : Col} {d : Nat}
    (h : -(d:Int) < 4*(x.1-u.1) ∧ 4*(x.1-u.1) < (d:Int) ∧
         -(d:Int) < 4*(x.2-u.2) ∧ 4*(x.2-u.2) < (d:Int)) :
    4 * norm (sub x u) < d := by
  unfold norm sub
  omega

/-- Cancel the common dilation and the additional dyadic scaling. -/
private theorem unscale (V r m L : Nat) (x p : Col)
    (h : 4 * norm (sub (TMError.scale ((L * 2^(r+1) * 2^V : Nat) : Int) x)
      (scale (((L * 2^(r+1) : Nat) : Int) * (m:Int)) p)) < L*m) :
    closeGrid V r m x := by
  let y := sub (TMError.scale ((2:Int)^V) x) (TMError.scale (m:Int) p)
  have heq : sub (TMError.scale ((L * 2^(r+1) * 2^V : Nat) : Int) x)
      (scale (((L * 2^(r+1) : Nat) : Int) * (m:Int)) p) =
      TMError.scale ((L * 2^(r+1) : Nat) : Int) y := by
    rw [Int.natCast_mul (L * 2^(r+1)),Int.natCast_pow 2 V]
    simp only [y,sub,scale,TMError.scale,Prod.mk.injEq,Int.mul_sub,Int.mul_assoc]
    exact ⟨rfl,rfl⟩
  rw [heq, TMError.norm_scale, Int.natAbs_natCast] at h
  refine ⟨p, Nat.lt_of_mul_lt_mul_left (a := L) ?_⟩
  change L*(2^(r+3)*norm y) < L*m
  have hp : (2:Nat)^(r+3) = 2^(r+1)*4 := by
    rw [show r + 3 = r + 1 + 2 by omega, Nat.pow_add]
  rw [hp]
  apply lt_of_eq_of_lt _ h
  ac_rfl

theorem grid_close (s : Word) (V m : Nat) (X : Obs) (hm : 0 < m)
    (h : clustered s (D s V m) V (16*V) (obs s V X)) :
    closeGrid V (rise (16*V) (level s s.length)) m (X s.length []) := by
  let r := rise (16*V) (level s s.length)
  let L := 2^(s.length+V+s.length-(V+r))
  have g := TMDilate.grid s V hm
  have hu : V+r ≤ grade V (16*V) s.length :=
    grade_mono V (16*V) (level_le s s.length)
  have hv : V ≤ V+r := Nat.le_add_right _ _
  have hf : D s V m (V+r) = L*m := rfl
  have hk : K s V = L * 2^(r+1) * 2^V := by
    have hlen := Nat.le_trans hu (TMDilate.grade_le s V)
    unfold L K
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hc : 2 * (D s V m V : Int) = ((L * 2^(r+1) : Nat) : Int) * (m:Int) := by
    rw [grid_scale g hv hu, Nat.add_sub_cancel_left, hf, Nat.pow_succ]
    simp only [Int.natCast_mul]
    change 2 * (_ * (_ * _)) = _ * (_ * (2:Int)) * _
    ac_rfl
  obtain ⟨p,hp,u,hcon,he⟩ := h
  have hd : 2 * (D s V m V : Int) ∣ period (D s V m (V+r)) (V+r) := by
    rw [g.den _ hu, ← g.den V (Nat.le_trans hv hu)]
    exact twice_dvd_period _ _
  obtain ⟨q,hq⟩ := div_as_scale (div_of_cong hd hcon hp)
  have ht : 4 * norm (sub (TMError.scale (K s V) (X s.length [])) u)
      < D s V m (V+r) := near_norm he
  rw [hk,hq,hc,hf] at ht
  exact unscale V r m L (X s.length []) q ht

end TMFine
