import TMLiftStep
import TMEquation11

/-!
# One signed square and every suffix observation

The first sign and the first branch bit represent the outermost matrix.
The geometric update is therefore evaluated from the tail of each word.
Writing D = b^M and r = b^(M-j), branch false keeps j and changes r to
D*r, while branch true changes j to M+j and keeps r. Both branches square D.
The amplitude represents the signed prefix L, with 0 ≤ L ≤ D-1.

All states are placed over one integer denominator by multiplying by the
exact ratio of the final denominator to the local one. Consequently the
positive steps have zero error in the congruence, and the error bound at
negative steps has no loss depending on the number of subsequent copies.
-/

namespace TMConcrete
open TMSelector TMKernel TMPositiveRun TMLiftStep
open TMError (scale add norm LocalBound)
open TMCrossing (Cong)

def height (D : Int) : Nat → Int
  | 0 => D
  | i+1 => (height D i)^2

def amplitude (D L : Int) : Word → Int
  | [] => L
  | a :: s => nextL a (height D s.length) (amplitude D L s)

def index (D r : Int) : Word → Int
  | [] => r
  | c :: w => nextR c (height D w.length) (index D r w)

/-- The factor lifting a numerator from height D through i further steps. -/
def boost : Int → Nat → Int
  | _, 0 => 1
  | D, i+1 => boost (D^2) i * (D+1)^2

def denom (D : Int) (s : Word) : Nat := (den (height D s.length)).toNat

def node (D L r : Int) (s w : Word) (i : Nat) : Col :=
  let d := height D s.length
  scale (boost d i) (z d (amplitude D L s) (index D r w))

def obs (D L r : Int) (s : Word) : Obs :=
  fun i w => node D L r (s.drop i) w i

theorem input (D L r : Int) (s : Word) :
    obs D L r s s.length [] = scale (boost D s.length) (z D L r) := by
  simp [obs,node,height,amplitude,index]

theorem output (D L r : Int) (s w : Word) :
    obs D L r s 0 w = z (height D s.length) (amplitude D L s) (index D r w) := by
  simp [obs,node,boost,scale]

theorem height_ge {D : Int} (hD : 2 ≤ D) (n : Nat) : 2 ≤ height D n := by
  induction n with
  | zero => exact hD
  | succ n ih => exact nextD_bound ih

theorem height_add (D : Int) (n i : Nat) :
    height D (n+i) = height (height D n) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (height D (n+i))^2 = (height (height D n) i)^2
    rw [ih]

theorem amplitude_bounds (s : Word) {D L : Int}
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1) :
    0 ≤ amplitude D L s ∧ amplitude D L s ≤ height D s.length - 1 := by
  induction s with
  | nil => exact ⟨h0,hL⟩
  | cons a s ih =>
    rw [List.length_cons, height, amplitude]
    exact nextL_bounds a (height_ge hD _) ih.1 ih.2

theorem index_bounds (w : Word) {D r R : Int}
    (hD : 2 ≤ D) (hr : 0 ≤ r) (hRr : R*r ≤ D) :
    0 ≤ index D r w ∧ R * index D r w ≤ height D w.length := by
  induction w with
  | nil => exact ⟨hr,hRr⟩
  | cons c w ih =>
    rw [List.length_cons, height, index]
    exact nextR_bounds c (height_ge hD _) ih.1 ih.2

theorem boost_pos {D : Int} (hD : 2 ≤ D) (i : Nat) : 0 < boost D i := by
  induction i generalizing D with
  | zero => exact Int.zero_lt_one
  | succ i ih =>
    rw [boost]
    exact Int.mul_pos (ih (nextD_bound hD)) (Int.pow_pos (by omega))

theorem boost_den (D : Int) (i : Nat) :
    boost D i * den D = den (height D i) := by
  induction i generalizing D with
  | zero => simp [boost,height]
  | succ i ih =>
    rw [boost, Int.mul_assoc, Int.mul_comm ((D+1)^2), ← den_sq, ih]
    have h : i+1 = 1+i := by omega
    rw [h, height_add D 1 i]
    rfl

theorem den_pos {D : Int} (hD : 2 ≤ D) : 0 < den D := by
  exact Int.pow_pos (by omega : 0 < D-1)

theorem denom_pos (s : Word) (D : Int) (hD : 2 ≤ D) : 0 < denom D s := by
  have := den_pos (height_ge hD s.length)
  unfold denom
  omega

theorem denom_eq (s : Word) (D : Int) (hD : 2 ≤ D) :
    (denom D s : Int) = den (height D s.length) :=
  Int.toNat_of_nonneg (Int.le_of_lt (den_pos (height_ge hD _)))

theorem suffix_denom (s : Word) (D : Int) (hD : 2 ≤ D) (i : Nat) (hi : i < s.length) :
    (denom D s : Int) =
      boost ((height D (s.drop (i+1)).length)^2) i * den ((height D (s.drop (i+1)).length)^2) := by
  rw [denom_eq s D hD, boost_den, List.length_drop, ← height, ← height_add]
  rw [show s.length-(i+1)+1+i=s.length by omega]


private theorem scale_cong (u : Int) {d : Int} {x y : Col} (h : Cong d x y) :
    Cong (u*d) (scale u x) (scale u y) := by
  unfold Cong scale
  simp only [← Int.mul_sub]
  exact ⟨Int.mul_dvd_mul_left u h.1, Int.mul_dvd_mul_left u h.2⟩

private theorem scale_add (u : Int) (x y : Col) :
    scale u (add x y) = add (scale u x) (scale u y) := by
  simp [scale,add,Int.mul_add]

private theorem scale_scale (u d : Int) (x : Col) :
    scale u (scale d x) = scale (u*d) x := by
  simp [scale,Int.mul_assoc]

def discrepancy (D L r : Int) (a c : Bool) (s w : Word) (i : Nat) : Col :=
  let d := height D s.length
  scale (boost (d^2) i) (error a c d (amplitude D L s) (index D r w))

theorem node_step (D L r : Int) (a c : Bool) (s w : Word) (i : Nat)
    (hw : w.length = s.length) :
    Cong (boost ((height D s.length)^2) i * den ((height D s.length)^2))
      (add (step a c (node D L r s w (i+1))) (discrepancy D L r a c s w i))
      (node D L r (a :: s) (c :: w) i) := by
  have h := scale_cong (boost ((height D s.length)^2) i)
    (lift_step a c (height D s.length) (amplitude D L s) (index D r w))
  rw [scale_add, scale_scale] at h
  simp only [node,discrepancy,List.length_cons,amplitude,index,hw,height,TMError.step_scale]
  exact h

theorem discrepancy_bound (a c : Bool) (s w : Word) (i : Nat)
    {D L r R : Int} (hw : w.length = s.length)
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1)
    (hr : 0 ≤ r) (hR : 1 ≤ R) (hRr : R*r ≤ D) :
    R * (norm (discrepancy D L r a c s w i) : Int) ≤
      8 * (boost ((height D s.length)^2) i * den ((height D s.length)^2)) := by
  obtain ⟨lo,hi⟩ := amplitude_bounds s hD h0 hL
  obtain ⟨lb,ub⟩ := index_bounds w hD hr hRr
  rw [hw] at ub
  have hd := height_ge hD s.length
  have ht := error_bound a c hd lo hi lb hR ub
  have hb := Int.le_of_lt (boost_pos (nextD_bound hd) i)
  unfold discrepancy
  simp only [TMError.norm_scale, Int.natCast_mul, Int.natAbs_of_nonneg hb]
  rw [Int.mul_left_comm R, Int.mul_left_comm 8]
  exact Int.mul_le_mul_of_nonneg_left ht hb

def delta (D L r : Int) (s w : Word) (i : Nat) : Col :=
  discrepancy D L r (s[i]?.getD false) (w[i]?.getD false)
    (s.drop (i+1)) (w.drop (i+1)) i

theorem dynamics (s w : Word) (D L r : Int) (hw : w.length = s.length) (hD : 2 ≤ D) :
    TMOrbit.Dynamics (denom D s) s w (obs D L r s) (delta D L r s w) := by
  intro i hi
  have hw' : i < w.length := by omega
  have hlen : (w.drop (i+1)).length = (s.drop (i+1)).length := by simp [hw]
  rw [suffix_denom s D hD i hi]
  simp only [delta, TMOrbit.observed, obs, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hw', Option.getD_some]
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hw']
  exact node_step D L r s[i] w[i] _ _ _ hlen

theorem local_errors (s w : Word) (D L r : Int) (R : Nat)
    (hw : w.length = s.length)
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1)
    (hr : 0 ≤ r) (hR : 1 ≤ R) (hRr : (R:Int)*r ≤ D) :
    LocalBound (s.zip w) (delta D L r s w) (8 * denom D s / R) := by
  intro i hi
  have hs : i < s.length := by simpa [hw] using hi
  have hw' : i < w.length := by omega
  have hlen : (w.drop (i+1)).length = (s.drop (i+1)).length := by simp [hw]
  simp only [delta, List.getElem_zip, List.getElem?_eq_getElem hs,
    List.getElem?_eq_getElem hw', Option.getD_some]
  cases ha : s[i] with
  | false => simp [discrepancy, norm, scale]
  | true =>
    simp only [↓reduceIte]
    apply (Nat.le_div_iff_mul_le hR).mpr
    rw [Nat.mul_comm _ R]
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_mul 8, suffix_denom s D hD i hs]
    exact discrepancy_bound true w[i] _ _ i hlen hD h0 hL hr (by omega) hRr

/-- No pathwise or local-error hypothesis is required for this observation. -/
theorem local_obs (s : Word) (D L r : Int) (R : Nat)
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1)
    (hr : 0 ≤ r) (hR : 1 ≤ R) (hRr : (R:Int)*r ≤ D) :
    TMRaw.Local s (denom D s) (8 * denom D s / R) (obs D L r s) := by
  intro w hw
  exact ⟨delta D L r s w, dynamics s w D L r hw hD,
    local_errors s w D L r R hw hD h0 hL hr hR hRr⟩

end TMConcrete
