import TMEnergyMix

/-! Square cells and the nine translations for rational torus points. -/
noncomputable section
namespace TMEnergyCell
open TMKernel (Col)
open TMSelector TMEnergyMix Finset
open scoped Classical

def near (m d : ℕ) (x y : Col) :=
  ∃ e : Col, TMCrossing.Div m (TMError.add (TMError.sub x y) e) ∧
    d * TMError.norm e ≤ m

def coord (m d : ℕ) (x : ℤ) : ZMod d := ↑(((d:ℤ)*x)/(m:ℤ))

def cell (m d : ℕ) (x : Col) : ZMod d × ZMod d :=
  (coord m d x.1, coord m d x.2)

private theorem remainder {m d : ℕ} (hm : 0 < m) (x y t : ℤ) :
    let a := (d:ℤ)*x/m - (d:ℤ)*y/m - (d:ℤ)*t
    let e := (m:ℤ)*t - (x-y)
    (-(m:ℤ)) < (m:ℤ)*a + (d:ℤ)*e ∧ (m:ℤ)*a + (d:ℤ)*e < (m:ℤ) := by
  dsimp only
  let X := (d:ℤ)*x
  let Y := (d:ℤ)*y
  have hm' : 0 < (m:ℤ) := by omega
  have eq : (m:ℤ)*(X/m - Y/m - (d:ℤ)*t) + (d:ℤ)*((m:ℤ)*t-(x-y)) = Y%m-X%m := by
    have h := Int.emod_add_mul_ediv X (m:ℤ)
    have h' := Int.emod_add_mul_ediv Y (m:ℤ)
    rw [show Y%(m:ℤ) = Y-m*(Y/m) by omega,show X%(m:ℤ) = X-m*(X/m) by omega]
    unfold X Y
    ring
  rw [eq]
  have := Int.emod_lt_of_pos X hm'
  have := Int.emod_lt_of_pos Y hm'
  have := Int.emod_nonneg X hm'.ne'
  have := Int.emod_nonneg Y hm'.ne'
  omega

theorem same_coord {m d : ℕ} (hm : 0 < m) {x y : ℤ} (h : coord m d x = coord m d y) :
    ∃ e : ℤ, (m:ℤ) ∣ x-y+e ∧ d * e.natAbs ≤ m := by
  obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mp h.symm
  let e := (m:ℤ)*t - (x-y)
  refine ⟨e, ⟨t,by dsimp [e]; ring⟩, ?_⟩
  have r := remainder (d:=d) hm x y t
  dsimp only at r
  rw [ht,sub_self,mul_zero,zero_add] at r
  have he : ((d:ℤ)*e).natAbs ≤ m := by dsimp [e]; omega
  simpa [Int.natAbs_mul] using he

theorem same {m d : ℕ} (hm : 0 < m) {x y : Col} (h : cell m d x = cell m d y) :
    near m d x y := by
  obtain ⟨p,hp,bp⟩ := same_coord (d:=d) hm (x:=x.1) (y:=y.1) (congrArg Prod.fst h)
  obtain ⟨q,hq,bq⟩ := same_coord (d:=d) hm (x:=x.2) (y:=y.2) (congrArg Prod.snd h)
  refine ⟨(p,q), ⟨hp,hq⟩, ?_⟩
  unfold TMError.norm
  simp only
  rcases le_total p.natAbs q.natAbs with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

def delta (d : ℕ) (i : Fin 3) : ZMod d := ((i.val:ℤ)-1 : ℤ)

theorem adjacent_coord {m d : ℕ} (hm : 0 < m) {x y e : ℤ}
    (h : (m:ℤ) ∣ x-y+e) (he : d * e.natAbs ≤ m) :
    ∃ i : Fin 3, coord m d x = coord m d y + delta d i := by
  obtain ⟨t,ht⟩ := h
  let a := (d:ℤ)*x/m - (d:ℤ)*y/m - (d:ℤ)*t
  have hm' : 0 < (m:ℤ) := by omega
  have r := remainder (d:=d) hm x y t
  dsimp only at r
  rw [show (m:ℤ)*t-(x-y)=e by omega] at r
  have de : ((d:ℤ)*e).natAbs ≤ m := by simpa [Int.natAbs_mul] using he
  have ha : -2 < a ∧ a < 2 := by
    change -(m:ℤ) < (m:ℤ)*a + (d:ℤ)*e ∧ (m:ℤ)*a + (d:ℤ)*e < (m:ℤ) at r
    constructor <;> apply lt_of_mul_lt_mul_left _ hm'.le <;> omega
  let i : Fin 3 := ⟨(a+1).toNat,by omega⟩
  have hi : (i.val:ℤ)-1 = a := by dsimp [i]; omega
  refine ⟨i,?_⟩
  unfold coord delta
  rw [hi,← Int.cast_add,ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-t,by unfold a; ring⟩

def shift (d : ℕ) (u : Fin 3 × Fin 3) : ZMod d × ZMod d :=
  (delta d u.1, delta d u.2)

theorem adjacent {m d : ℕ} (hm : 0 < m) {x y : Col} (h : near m d x y) :
    ∃ u, cell m d x = cell m d y + shift d u := by
  obtain ⟨e,⟨h₁,h₂⟩,he⟩ := h
  obtain ⟨i,hi⟩ := adjacent_coord hm (x:=x.1) (y:=y.1) (e:=e.1) h₁
    ((Nat.mul_le_mul_left d (le_max_left _ _)).trans he)
  obtain ⟨j,hj⟩ := adjacent_coord hm (x:=x.2) (y:=y.2) (e:=e.2) h₂
    ((Nat.mul_le_mul_left d (le_max_right _ _)).trans he)
  exact ⟨(i,j), Prod.ext hi hj⟩

end TMEnergyCell
