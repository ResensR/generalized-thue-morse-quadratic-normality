import TMEnergyCell
import TMAligned

/-! Two nonparallel near-incidences determine a cell with a bounded label. -/
noncomputable section
namespace TMTag
open TMAligned TMKernel TMGeometry TMEnergyCell Finset
open scoped Classical

abbrev Label := ℤ × ℤ × ℤ

def tags (A : ℕ) : Finset Label :=
  let B : ℤ := ((2*A*A:ℕ):ℤ)
  Icc (-B) B ×ˢ Icc (-B) B ×ˢ Icc (-B) B

def coordHit (R m E : ℕ) (d a x : ℤ) :=
  ∃ k : ℤ, k % d = a ∧ R*(d*x-(m:ℤ)*k).natAbs ≤ E*m

def tagged (R m E : ℕ) (z : Label) (x : Col) :=
  z.1 ≠ 0 ∧ coordHit R m E z.1 z.2.1 x.1 ∧ coordHit R m E z.1 z.2.2 x.2

theorem label {p q x : Col} {A B R m : ℕ}
    (hp : TMContraction.norm p ≤ A) (hq : TMContraction.norm q ≤ A)
    (hd : det p q ≠ 0)
    (hu : small R m (dot p x) B) (hv : small R m (dot q x) B) :
    ∃ z ∈ tags A, tagged R m (2*A*B) z x := by
  have hx := eliminate (h:=1) hp hq (by simpa using hu : small R m (1*dot p x) B)
    (by simpa using hv)
  have hy : small R m (det p q*x.2) (2*A*B) := by
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := hv
    refine ⟨p.1*v-q.1*u,?_⟩
    rw [show det p q*x.2 - (m:ℤ)*(p.1*v-q.1*u) =
        p.1*(dot q x-m*v) - q.1*(dot p x-m*u) by unfold det dot; ring]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _))
    rw [Nat.mul_add, Int.natAbs_mul, Int.natAbs_mul, Nat.mul_left_comm (R:ℤ).toNat,
      Nat.mul_left_comm (R:ℤ).toNat, Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    unfold TMContraction.norm at hp hq
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) hv) (Nat.mul_le_mul (by omega) hu)
  have hdet : (det p q).natAbs ≤ 2*A*A := by
    unfold TMContraction.norm at hp hq
    unfold det
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.two_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
      (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨u,hu'⟩ := hx
  obtain ⟨v,hv'⟩ := hy
  simp only [one_mul,Int.toNat_natCast,Int.natAbs_natCast] at hu' hv'
  refine ⟨(det p q,u%det p q,v%det p q),?_,hd,⟨u,rfl,hu'⟩,⟨v,rfl,hv'⟩⟩
  have h₁ := Int.emod_lt u hd
  have h₂ := Int.emod_lt v hd
  have h₃ := Int.emod_nonneg u hd
  have h₄ := Int.emod_nonneg v hd
  simp only [tags,mem_product,mem_Icc]
  omega

private theorem coord_close {R m E V : ℕ} {d a x y : ℤ}
    (hr : 0 < R) (hR : V*(E+E) ≤ R) (hd : d ≠ 0)
    (hx : coordHit R m E d a x) (hy : coordHit R m E d a y) :
    ∃ e : ℤ, (m:ℤ) ∣ x-y+e ∧ V*e.natAbs ≤ m := by
  obtain ⟨s,hs,hs'⟩ := hx
  obtain ⟨t,ht,ht'⟩ := hy
  obtain ⟨k,hk⟩ := Int.ModEq.dvd (show t ≡ s [ZMOD d] from ht.trans hs.symm)
  let e := (m:ℤ)*k-(x-y)
  refine ⟨e,⟨k,by unfold e; ring⟩,?_⟩
  have h : R*e.natAbs ≤ (E+E)*m := by
    have h₁ : e.natAbs ≤ (d*e).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by omega)
    apply le_trans (Nat.mul_le_mul_left _ h₁)
    rw [show d*e = (d*y-(m:ℤ)*t)-(d*x-(m:ℤ)*s) by
          unfold e
          rw [mul_sub d,mul_left_comm d,←hk]
          ring, Nat.add_mul]
    apply le_trans (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _))
    rw [Nat.mul_add]
    exact Nat.add_le_add ht' hs'
  by_cases hE : E = 0
  · subst E
    · simp only [Nat.zero_add,Nat.zero_mul, nonpos_iff_eq_zero, Nat.mul_eq_zero] at h
      rw [h.resolve_left (by omega), Nat.mul_zero]
      exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < E+E by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (E+E)]
  exact (Nat.mul_le_mul_right _ hR).trans h

theorem nearby {R m E V : ℕ} {z : Label} {x y : Col} (hr : 0<R)
    (hR : V*(E+E) ≤ R) (hx : tagged R m E z x) (hy : tagged R m E z y) :
    near m V x y := by
  obtain ⟨u,hu,au⟩ := coord_close hr hR hx.1 hx.2.1 hy.2.1
  obtain ⟨v,hv,av⟩ := coord_close hr hR hx.1 hx.2.2 hy.2.2
  refine ⟨(u,v),⟨hu,hv⟩,?_⟩
  change V*max u.natAbs v.natAbs ≤ m
  rcases le_total u.natAbs v.natAbs with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

end TMTag
