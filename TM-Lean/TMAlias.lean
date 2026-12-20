import TMProject
import TMDiscard
import TMBudget

/-! A uniform reduction to a mixed row. Even when the original base is
odd, we can use the estimate at modulus 16 times the desired modulus.
The same calculation absorbs a scale a lost in making the row mixed. -/
namespace TMAlias
open TMGeometry TMSelector TMDiscard TMProject
open TMContraction (norm)

def liftCoord (M a i : Nat) (t : Int) := (t + M*(i:Int)) / a

theorem lift_coord {M a : Nat} (ha : 0<a) {x t : Int} (h : (M:Int) ∣ a*x-t) :
    ∃ i : Nat, i < 16*a ∧ (↑(16*M:Nat):Int) ∣ x-liftCoord M a i t := by
  obtain ⟨z,hz⟩ := h
  let l : Int := z%(16*(a:Int))
  let q : Int := z/(16*(a:Int))
  have e : l+16*a*q=z := Int.emod_add_mul_ediv _ _
  have hl : 0 ≤ l := Int.emod_nonneg _ (by omega)
  have hu : l<16*a := Int.emod_lt_of_pos _ (by omega)
  refine ⟨l.toNat,by omega,q,?_⟩
  unfold liftCoord
  rw [Int.toNat_of_nonneg hl]
  have he : t+M*l = (x-↑(16*M:Nat)*q)*(a:Int) := by
    push_cast
    rw [← e] at hz
    grind
  rw [Int.ediv_eq_of_eq_mul_left (by omega : (a:Int) ≠ 0) he]
  omega

theorem gcd_bound (p : Point) : Nat.gcd p.1.natAbs p.2.natAbs ≤ norm p := by
  unfold norm
  by_cases h : p.1.natAbs=0
  · simp [h]
  have := Nat.gcd_le_left p.2.natAbs (by omega : 0<p.1.natAbs)
  omega

theorem project_scale {p : Point} (ok : usable p) (s : List Bool) (M B : Nat)
    (mixed_bound : ∀ u : Point, mixed u → ∀ t : Point,
      (16*M)^2 * count s.length (fun w => TMProject.congr (16*M) (act s w u) t) ≤
      16*B*(Nat.gcd u.1.natAbs u.2.natAbs)^2 * 2^s.length)
    (t : Point) :
    M^2 * count s.length (fun w => TMProject.congr M (act s w p) t) ≤
    16*B*(norm p)^2 * 2^s.length := by
  obtain ⟨a,ha,u,hu,rfl⟩ := ok
  let F (i j : Nat) (w : List Bool) :=
    TMProject.congr (16*M) (act s w u)
      (liftCoord M a i t.1, liftCoord M a j t.2)
  have one (i j : Nat) : (16*M)^2 * count s.length (F i j) ≤
      16*B*(norm u)^2 * 2^s.length :=
    Nat.le_trans (mixed_bound u hu _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (gcd_bound u) _)))
  have two (i : Nat) := TMBudget.finite_sum s.length _ _ (16*a) (F i) (fun j _ => one i j)
  have all := TMBudget.finite_sum s.length _ _ (16*a)
    (fun i w => ∃ j, j < 16*a ∧ F i j w) (fun i _ => two i)
  apply Nat.le_of_mul_le_mul_left (c:=16^2) _ (by decide)
  rw [← Nat.mul_assoc, ← Nat.mul_pow, norm_scale]
  apply Nat.le_trans _ (Nat.le_trans all (Nat.le_of_eq (by simp only [Nat.pow_two]; ac_rfl)))
  apply Nat.mul_le_mul_left
  apply count_mono
  intro w _ he
  unfold act at he
  rw [rows_scale] at he
  obtain ⟨i,hi,xi⟩ := lift_coord ha (x:=(act s w u).1) he.1
  obtain ⟨j,hj,xj⟩ := lift_coord ha (x:=(act s w u).2) he.2
  exact ⟨i,hi,j,hj,xi,xj⟩

theorem split (M : Nat) (h : 0<M) :
    ∃ r k, M = 2^r*(2*k+1) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases he : M%2=0
    · obtain ⟨r,k,hk⟩ := ih (M/2) (by omega) (by omega)
      exact ⟨r+1,k,by rw [Nat.pow_succ',Nat.mul_assoc,←hk]; omega⟩
    · exact ⟨0,M/2,by simp;omega⟩

end TMAlias
