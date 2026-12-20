import TMActual

namespace TMOddFiber
open TMReach TMGeometry TMNormalize TMJoint
variable {k : Nat}
attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast

def act (h : Point) (X : Target k) : R k × R k :=
  ((h.1 : R k) * X.val.a + (h.2 : R k) * X.val.c,
    (h.1 : R k) * X.val.b + (h.2 : R k) * X.val.d)

local infixl:70 " ⊙ " => TMAlgebra.mul

private theorem adj_det (X : Target k) : TMShear.det (adj X.val) = 1 := by
  have h := X.property
  simp only [TMShear.det,adj] at *
  grind

private def times (X Y : Target k) : Target k :=
  ⟨X.val ⊙ Y.val,by rw [TMShear.det_mul,X.property,Y.property,Lean.Grind.Semiring.one_mul]⟩

private def inverse (X : Target k) : Target k := ⟨adj X.val,adj_det X⟩

private theorem cancel (X Y : Target k) : times (times X Y) (inverse Y) = X := by
  apply Subtype.ext
  have h := Y.property
  simp only [times,inverse,TMAlgebra.mul,adj,TMShear.det] at *
  cases hx : X.val
  simp only [TMAlgebra.Mat.mk.injEq]
  grind

private theorem cancel' (X Y : Target k) : times (times X (inverse Y)) Y = X := by
  apply Subtype.ext
  have h := Y.property
  simp only [times,inverse,TMAlgebra.mul,adj,TMShear.det] at *
  cases hx : X.val
  simp only [TMAlgebra.Mat.mk.injEq]
  grind

private theorem restore (X : Target k) : (times X (inverse X)).val = TMAlgebra.I := by
  have h := X.property
  simp only [times,inverse,TMAlgebra.mul,adj,TMShear.det,TMAlgebra.I,TMAlgebra.Mat.mk.injEq] at *
  grind

private def applyMat (x : R k × R k) (Z : Target k) : R k × R k :=
  (x.1 * Z.val.a + x.2 * Z.val.c, x.1 * Z.val.b + x.2 * Z.val.d)

private theorem act_times (h : Point) (X Y : Target k) :
    act h (times X Y) = applyMat (act h X) Y := by
  simp only [times,act,applyMat,TMAlgebra.mul,Prod.mk.injEq]
  grind

private theorem card_transfer (h : Point) (y : R k × R k) {ι : Type} [Fintype ι]
    (tilt : ι → Target k) (hinj : Function.Injective (fun i => act h (tilt i))) :
    Fintype.card {X : Target k // act h X = y} * Fintype.card ι ≤ Fintype.card (Target k) := by
  by_cases hz : ∃ Z : Target k, act h Z = y
  · obtain ⟨Z,hZ⟩ := hz
    let F := {X : Target k // act h X = y}
    let f (b : F × ι) := times (times b.1.val (inverse Z)) (tilt b.2)
    have hf (b : F × ι) : act h (f b) = act h (tilt b.2) := by
      unfold f
      rw [act_times,act_times,b.1.property,← hZ,←act_times]
      simp only [act,applyMat,restore,TMAlgebra.I,Prod.mk.injEq]
      grind
    rw [← Fintype.card_prod]
    apply Fintype.card_le_of_injective f
    rintro ⟨X,i⟩ ⟨Y,j⟩ he
    have hi : i = j := hinj ((hf (X,i)).symm.trans ((congrArg (act h) he).trans (hf (Y,j))))
    subst j
    have he' := congrArg (fun T => times T (inverse (tilt i))) he
    simp only [f,cancel] at he'
    have hh := congrArg (fun T => times T Z) he'
    simp only [cancel'] at hh
    exact Prod.ext (Subtype.ext hh) rfl
  · have : IsEmpty {X : Target k // act h X = y} := ⟨fun X => hz ⟨X.val,X.property⟩⟩
    simp

private theorem gcd_pos (h : Point) (hh : h ≠ (0,0)) : 0 < Int.gcd h.1 h.2 := by
  by_contra! hzero
  obtain ⟨hx,hy⟩ := Nat.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hzero)
  apply hh
  exact Prod.ext (by simp at hx; exact hx) (by simp at hy; exact hy)

/-- Bézout straightens the integer row before reduction. -/
private theorem straighten (k : Nat) (h : Point) (hh : h ≠ (0,0)) :
    ∃ W : Target k, act h W = ((Int.gcd h.1 h.2 : R k),0) := by
  let c := Int.gcd h.1 h.2
  let r := Int.gcdA h.1 h.2
  let s := Int.gcdB h.1 h.2
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left h.1 h.2
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right h.1 h.2
  have hp : 0 < c := gcd_pos h hh
  have hc : (c:Int) = h.1*r + h.2*s := Int.gcd_eq_gcd_ab h.1 h.2
  have hd : r*a - (-b)*s = 1 := by
    apply Int.eq_of_mul_eq_mul_left (show (c:Int) ≠ 0 by omega)
    change h.1 = (c:Int)*a at ha
    change h.2 = (c:Int)*b at hb
    rw [ha,hb] at hc
    grind
  have hz : h.1*(-b) + h.2*a = 0 := by rw [ha,hb]; grind
  have hm : TMShear.det (⟨r,-(b : R k),s,a⟩ : OddMat k) = 1 := by
    have v := congrArg (fun z : Int => (z : R k)) hd
    simp only [Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_sub,
      Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one] at v
    exact v
  refine ⟨⟨_,hm⟩,?_⟩
  have v := congrArg (fun z : Int => (z : R k)) hc.symm
  have u := congrArg (fun z : Int => (z : R k)) hz
  simp only [Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_neg,
    Lean.Grind.Ring.intCast_zero,Lean.Grind.Ring.intCast_natCast] at u v
  exact Prod.ext v u

private theorem geometric (x : R k) (l : Nat) :
    ∃ u : R k, (1+x)*u = 1-(-x)^l := by
  induction l with
  | zero => exact ⟨0,by rw [Lean.Grind.Semiring.pow_zero]; grind⟩
  | succ l ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨1-x*u,?_⟩
    rw [Lean.Grind.Semiring.pow_succ]
    grind

private theorem pivot (k B l : Nat) (hq : 2*k+1 ∣ B^l) (i : Nat) :
    ∃ u : R k, (1+(B : R k)*(i : R k))*u = 1 := by
  have hb : (B : R k)^l = 0 := by
    rw [← Lean.Grind.Semiring.natCast_pow]
    apply Fin.ext
    rw [Lean.Grind.Fin.val_natCast, Nat.mod_eq_zero_of_dvd hq]
    rfl
  have hpow (x y : R k) (m : Nat) : (x*y)^m = x^m*y^m := by
    induction m with
    | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind
    | succ n ih => simp only [Lean.Grind.Semiring.pow_succ,ih]; grind
  obtain ⟨u,hu⟩ := geometric ((B : R k)*(i : R k)) l
  refine ⟨u,?_⟩
  rw [hu,show -((B : R k)*(i : R k)) = (B : R k)*(-(i : R k)) by grind,hpow,hb]
  grind

private def steps (k d : Nat) := (2*k)/d + 1

private theorem range_lt {d : Nat} (i : Fin (steps k d)) : d*i.val < 2*k+1 := by
  have hi : i.val ≤ 2*k/d := Nat.le_of_lt_succ i.isLt
  have hm := Nat.mul_le_mul_left d hi
  have hh := Nat.div_mul_le_self (2*k) d
  rw [Nat.mul_comm] at hh
  omega

private theorem distinguish (k d : Nat) (hd : 0 < d) (i j : Fin (steps k d))
    (h : (d : R k)*(i.val : R k) = (d : R k)*(j.val : R k)) : i = j := by
  rw [←Lean.Grind.Semiring.natCast_mul,←Lean.Grind.Semiring.natCast_mul] at h
  have hv := congrArg Fin.val h
  rw [Lean.Grind.Fin.val_natCast,Lean.Grind.Fin.val_natCast,Nat.mod_eq_of_lt (range_lt i),
      Nat.mod_eq_of_lt (range_lt j)] at hv
  exact Fin.ext (Nat.mul_left_cancel hd hv)

private theorem orbit (k B l : Nat) (hB : 0 < B) (hq : 2*k+1 ∣ B^l)
    (h : Point) (hh : h ≠ (0,0)) :
    let c := Int.gcd h.1 h.2
    ∃ tilt : Fin (steps k (c*B)) × Fin (steps k c) → Target k,
      Function.Injective (fun i => act h (tilt i)) := by
  let c := Int.gcd h.1 h.2
  have hc : 0 < c := gcd_pos h hh
  obtain ⟨W,hW⟩ := straighten k h hh
  let u (i : Nat) := Classical.choose (pivot k B l hq i)
  let U (i j : Nat) : Target k :=
    ⟨⟨1+(B : R k)*(i : R k),(j : R k),0,u i⟩,by
      have hu : (1+(B : R k)*(i : R k))*u i = 1 := Classical.choose_spec (pivot k B l hq i)
      simp only [TMShear.det]
      grind⟩
  have value (i j : Nat) : act h (times W (U i j)) =
      ((c : R k) + ((c*B : Nat) : R k)*(i : R k),(c : R k)*(j : R k)) := by
    rw [act_times,hW]
    simp only [applyMat,U,Lean.Grind.Semiring.natCast_mul,Prod.mk.injEq,c]
    grind
  refine ⟨fun p => times W (U p.1.val p.2.val),?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ hv
  simp only [value,Prod.mk.injEq] at hv
  refine Prod.ext (distinguish k (c*B) (Nat.mul_pos hc hB) i i' ?_)
    (distinguish k c hc j j' hv.2)
  grind

/-- The cardinality of any fiber is bounded by the reciprocal of the
explicit orbit size. The modulus may be any divisor of a power of B. -/
theorem bound (k B l : Nat) (hB : 0 < B) (hq : 2*k+1 ∣ B^l)
    (h : Point) (hh : h ≠ (0,0)) (y : R k × R k) :
    (2*k+1)^2 * Fintype.card {X : Target k // act h X = y} ≤
      B * (Nat.gcd h.1.natAbs h.2.natAbs)^2 * Fintype.card (Target k) := by
  let c := Int.gcd h.1 h.2
  let F := Fintype.card {X : Target k // act h X = y}
  have hc : 0 < c := gcd_pos h hh
  obtain ⟨tilt,ht⟩ := orbit k B l hB hq h hh
  have hf := card_transfer h y tilt ht
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hf
  have hi : 2*k+1 ≤ c*B * steps k (c*B) := Nat.lt_mul_div_succ _ (Nat.mul_pos hc hB)
  have hj : 2*k+1 ≤ c * steps k c := Nat.lt_mul_div_succ _ hc
  change (2*k+1)^2*F ≤ B*c^2*Fintype.card (Target k)
  calc
    _ ≤ (c*B * steps k (c*B)) * (c * steps k c) * F := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hj)
    _ = B*c^2 * (F*(steps k (c*B)*steps k c)) := by
      rw [Nat.pow_two]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hf

end TMOddFiber
