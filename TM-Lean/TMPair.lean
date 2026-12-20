import TMConcrete
/-! Shared branch trajectories. No conditional distribution is imposed
on successful paths. Both points use the same local bit. -/
namespace TMPair
open TMSelector TMPositiveRun TMKernel TMOrbit TMError TMConcrete TMEquation11

def diff (X Y : Obs) : Obs := fun i w => sub (X i w) (Y i w)

theorem sub_norm (p q : Col) : norm (sub p q) ≤ norm p + norm q := by
  have := Int.natAbs_sub_le p.1 q.1
  have := Int.natAbs_sub_le p.2 q.2
  unfold norm sub
  omega

theorem local_diff {s : Word} {m d : Nat} {X Y : Obs}
    (hx : TMRaw.Local s m d X) (hy : TMRaw.Local s m d Y) :
    TMRaw.Local s m (2*d) (diff X Y) := by
  intro w hw
  obtain ⟨δ,h₁,b₁⟩ := hx w hw
  obtain ⟨γ,h₂,b₂⟩ := hy w hw
  refine ⟨fun i => sub (δ i) (γ i),?_,?_⟩
  · intro i hi
    have ha := h₁ i hi
    have hb := h₂ i hi
    simp only [observed,diff,step_sub] at *
    refine ⟨?_,?_⟩
    · have h := Int.dvd_sub ha.1 hb.1
      simp only [add,sub] at h ⊢
      rw [show ∀ a b c d e f : Int, a-d+(b-e)-(c-f)=a+b-c-(d+e-f) by intros; omega]
      exact h
    · have h := Int.dvd_sub ha.2 hb.2
      simp only [add,sub] at h ⊢
      rw [show ∀ a b c d e f : Int, a-d+(b-e)-(c-f)=a+b-c-(d+e-f) by intros; omega]
      exact h
  · intro i hi
    have a := b₁ i hi
    have b := b₂ i hi
    apply Nat.le_trans (sub_norm _ _)
    split at a <;> split at b <;> split <;> omega

theorem local_budget (m N : Nat) (hn : 4 ≤ N) :
    2^(2*N)*(2*(8*m/2^(3*N))) ≤ m := by
  have hd := Nat.mul_div_le (8*m) (2^(3*N))
  have h : 8 * (2^(2*N)*2) ≤ 2^(3*N) := by
    rw [show (8:Nat)=2^3 from rfl,← Nat.pow_succ, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left (c:=8) _ (by decide)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [← Nat.mul_assoc] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) hd

theorem grid_cancel {m m' : Nat} {K : Int} (_hm : 0<m) (hm' : 0<m')
    (hk : K*(m:Int)=(m':Int)) (V R : Nat) (p : Col) :
    nearGrid V R m' (scale K p) → nearGrid V R m p := by
  have hK : 0 < K.natAbs := by
    have h : K ≠ 0 := by intro h; rw [h,Int.zero_mul] at hk; omega
    omega
  have eq : K.natAbs*m=m' := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hk
  rintro ⟨q,hq⟩
  refine ⟨q,?_⟩
  rw [←hk,show sub (scale ((2:Int)^V) (scale K p)) (scale (K*m) q) =
    scale K (sub (scale ((2:Int)^V) p) (scale m q)) by
      simp only [scale,sub,Prod.mk.injEq]; constructor <;> grind,
    norm_scale,Nat.mul_left_comm] at hq
  apply Nat.le_of_mul_le_mul_left (c:=K.natAbs) _ hK
  rw [Nat.mul_left_comm K.natAbs (2^V),eq]
  exact hq

def pair (D L r t : Int) (s : Word) := diff (obs D L r s) (obs D L t s)

theorem from_prefix (s : Word) (D L r t : Int) (V N : Nat)
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1) (hr : 0≤r) (ht : 0≤t)
    (hi : (2:Int)^(3*N)*r ≤ D) (hi' : (2:Int)^(3*N)*t ≤ D)
    (half : N ≤ 2*TMLevels.level s s.length) (upper : TMLevels.level s s.length ≤ N)
    (large : 32*(V+1) ≤ N) :
    2^(V+1)*count s.length (TMRaw.collide (denom D s) V (pair D L r t s)) ≤
      (16*V+42+2^(V+1)*indicator (nearGrid V (N/32) (TMLiftStep.den D).toNat
          (sub (TMLiftStep.z D L r) (TMLiftStep.z D L t)))) * 2^s.length := by
  have h₁ := local_obs s D L r (2^(3*N)) hD h0 hL hr (Nat.pow_pos (by decide)) (by simpa using hi)
  have h₂ := local_obs s D L t (2^(3*N)) hD h0 hL ht (Nat.pow_pos (by decide)) (by simpa using hi')
  have hm := denom_pos s D hD
  have h := equation11 (V:=V) hm (local_diff h₁ h₂) half upper large
    (local_budget _ _ (by omega))
  apply Nat.le_trans h
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have hd := den_pos hD
  rw [diff,input,input, show sub (scale (boost D s.length) (TMLiftStep.z D L r))
      (scale (boost D s.length) (TMLiftStep.z D L t)) =
      scale (boost D s.length) (sub (TMLiftStep.z D L r) (TMLiftStep.z D L t)) by
      simp [sub,scale,Int.mul_sub]]
  have hbk : boost D s.length * ((TMLiftStep.den D).toNat:Int) = (denom D s:Int) := by
    rw [Int.toNat_of_nonneg (by omega),boost_den,denom_eq _ _ hD]
  have imp := grid_cancel (by omega) hm hbk V (N/32)
    (sub (TMLiftStep.z D L r) (TMLiftStep.z D L t))
  unfold indicator
  split <;> split <;> first | omega | exact False.elim (by solve_by_elim)

end TMPair
