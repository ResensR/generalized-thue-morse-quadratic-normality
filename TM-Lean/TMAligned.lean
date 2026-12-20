import TMConcrete
import TMDiscard
import TMReadout

/-!
# Adjacent aligned blocks, §5.1

All point coordinates are integral numerators with their denominators stated
explicitly. The path of block i is the binary word in matrix-product order,
with the lowest bit acting first on a column. The observed error along a
row is estimated by telescoping on a common denominator. No independence,
limit, irrationality or distributional assumption enters the argument.
-/

namespace TMAligned

open TMSelector TMKernel TMPositiveRun TMConcrete
open TMGeometry (det block rowStep rows)
open TMContraction (norm)
open TMError (scale add)
open TMOrbit (observed)

/-- Circular distance from x/m to an integer is at most B/D, for D,m positive. -/
def small (D m x : Int) (B : Nat) : Prop :=
  ∃ k : Int, D.toNat * (x-m*k).natAbs ≤ B*m.natAbs

def path (s : Word) (i : Int) : Word :=
  ((block s.reverse i).map Prod.snd).reverse

def row (s : Word) (i : Int) : Col := rows (block s.reverse i) (0,1)

def determinant (s : Word) (i : Int) : Int := det (row s i) (row s (i+1))

def outputSmall (s : Word) (D L h i : Int) (B : Nat) : Prop :=
  small D (denom D s) (h*(obs D L 1 s 0 (path s i)).2) B

private theorem signs (s : Word) (i : Int) : (block s i).map Prod.fst = s := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih => simp [block,ih]

private theorem reconstruct (w : TMGeometry.Word) :
    (w.map Prod.fst).zip (w.map Prod.snd) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem path_zip (s : Word) (i : Int) :
    (s.zip (path s i)).reverse = block s.reverse i := by
  have h := reconstruct (block s.reverse i).reverse
  rw [List.map_reverse,List.map_reverse,signs,List.reverse_reverse] at h
  exact (congrArg List.reverse h).trans (List.reverse_reverse _)

theorem path_length (s : Word) (i : Int) : (path s i).length = s.length := by
  have h := congrArg List.length (signs s.reverse i)
  simp only [List.length_map,List.length_reverse] at h
  simp [path,h]

theorem det_odd (s : Word) (i : Int) (hs : 1 ≤ s.length) :
    ¬ 2 ∣ determinant s i := by
  have h := TMGeometry.block_congruence s.reverse i (i+1) (0,1) (0,1)
    (by rfl) (by rfl) 1 (by simpa using hs)
  rw [Int.pow_one] at h
  intro hd
  have := h.mp hd
  omega

def dot (p x : Col) : Int := p.1*x.1 + p.2*x.2

private theorem dot_bound (p x : Col) :
    (dot p x).natAbs ≤ norm p * TMError.norm x := by
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul]
  unfold norm TMError.norm
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
    (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

theorem row_bound (s : Word) (i : Int) : norm (row s i) ≤ 3^s.length := by
  have h := congrArg List.length (signs s.reverse i)
  simp only [List.length_map,List.length_reverse] at h
  have u := TMDiscard.norm_growth (block s.reverse i) (0,1)
  rw [h, show norm (0,1) = 1 from rfl, Nat.mul_one] at u
  exact u

/-- The exact scalar identity for one step with a modular carry. -/
private theorem step_error (a c : Bool) (p x y δ : Col) (m : Int)
    (hc : TMCrossing.Cong m (add (step a c y) δ) x) :
    ∃ t : Int, dot p x - dot (rowStep a c p) y - m*t = dot p δ := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hc
  refine ⟨-(p.1*u + p.2*v), ?_⟩
  cases a <;> cases c <;>
    simp [step,rowStep,TMGeometry.coeff,add,dot] at hu hv ⊢ <;> grind

def readRow (s w : Word) (j : Nat) :=
  rows ((s.zip w).take j).reverse (0,1)

private theorem readRow_succ {s w : Word} (hw : w.length = s.length)
    {j : Nat} (hj : j < s.length) :
    readRow s w (j+1) = rowStep s[j] (w[j]?.getD false) (readRow s w j) := by
  have ht : j < (s.zip w).length := by simpa [hw] using hj
  unfold readRow
  rw [List.take_succ_eq_append_getElem ht, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.getElem_zip,
    List.getElem?_eq_getElem (by omega : j < w.length)]
  rfl

private theorem readRow_bound (s w : Word) (j : Nat) : norm (readRow s w j) ≤ 3^j := by
  have h := TMDiscard.norm_growth ((s.zip w).take j).reverse (0,1)
  rw [List.length_reverse, List.length_take, show norm (0,1)=1 from rfl, Nat.mul_one] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))

theorem prefix_error {s w : Word} {m d : Nat} {X : Obs} {δ : Nat → Col}
    (hw : w.length = s.length)
    (dyn : TMOrbit.Dynamics m s w X δ) (hb : TMError.LocalBound (s.zip w) δ d)
    (j : Nat) (hj : j ≤ s.length) :
    ∃ t : Int, ((X 0 w).2 - dot (readRow s w j) (observed X w j) - (m:Int)*t).natAbs
      ≤ 3^j*d := by
  induction j with
  | zero => exact ⟨0, by simp [readRow,rows,dot,observed]⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih (by omega)
    obtain ⟨u,hu⟩ := step_error _ _ (readRow s w j) _ _ _ _ (dyn j hj)
    have hj' : j < (s.zip w).length := by simp [hw]; omega
    have hd := hb j hj'
    have hd' : TMError.norm (δ j) ≤ d := by split at hd <;> omega
    have hδ := Nat.le_trans (dot_bound (readRow s w j) (δ j))
      (Nat.mul_le_mul (readRow_bound _ _ _) hd')
    refine ⟨t+u, ?_⟩
    rw [readRow_succ hw hj]
    have ha := Int.natAbs_add_le
      ((X 0 w).2 - dot (readRow s w j) (observed X w j) - (m:Int)*t)
      (dot (readRow s w j) (δ j))
    rw [← hu] at ha
    rw [show ∀ a b c d e : Int, (a-b-d)+(b-c-e) = a-c-(d+e) from
        fun _ _ _ _ _ => by omega, ← Int.mul_add] at ha
    apply Nat.le_trans ha
    rw [hu, Nat.pow_succ', Nat.mul_assoc]
    omega


theorem path_error (s : Word) (D L i : Int) (hD : 2 ≤ D)
    (h0 : 0 ≤ L) (hL : L ≤ D-1) :
    ∃ t : Int,
      ((obs D L 1 s 0 (path s i)).2 -
       dot (row s i) (scale (boost D s.length) (TMLiftStep.z D L 1)) -
       (denom D s : Int)*t).natAbs ≤ 3^s.length * (8*denom D s / D.toNat) := by
  have hw := path_length s i
  obtain ⟨δ,hδ,hb⟩ := local_obs s D L 1 D.toNat hD h0 hL (by decide)
    (by omega) (by rw [Int.mul_one]; omega) (path s i) hw
  have h := prefix_error hw hδ hb s.length (Nat.le_refl _)
  unfold observed readRow at h
  have hdrop : (path s i).drop s.length = [] :=
    List.drop_eq_nil_of_le (Nat.le_of_eq hw)
  have hzip : (s.zip (path s i)).length ≤ s.length := by simp [hw]
  rw [hdrop,input,List.take_of_length_le hzip,path_zip] at h
  exact h

/-- Correct an integer witness for a small output by the accumulated carry. -/
private theorem shift_small {D x y h : Int} {m k B : Nat} 
    (hs : small D m (h*x) B)
    (he : ∃ t : Int, (x-y-(m:Int)*t).natAbs ≤ k * (8*m/D.toNat)) :
    small D m (h*y) (B + 8*k*h.natAbs) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨t,ht⟩ := he
  refine ⟨a-h*t,?_⟩
  rw [show h*y - (m:Int)*(a-h*t) =
    h*x - m*a - h*(x-y-m*t) by grind]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _))
  rw [Nat.mul_add, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.add_mul]
  rw [Int.natAbs_natCast] at ha
  apply Nat.add_le_add ha
  have hq := Nat.mul_div_le (8*m) D.toNat
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
  calc
    _ = (k*h.natAbs) * (D.toNat * (8*m/D.toNat)) := by ac_rfl
    _ ≤ (k*h.natAbs)*(8*m) := Nat.mul_le_mul_left _ hq
    _ = _ := by ac_rfl

private theorem cancel_small {a D m x : Int} {B : Nat} (ha : 0 < a)
    (hs : small D (a*m) (a*x) B) : small D m x B := by
  obtain ⟨k,hk⟩ := hs
  refine ⟨k,?_⟩
  rw [Int.mul_assoc, ← Int.mul_sub, Int.natAbs_mul, Int.natAbs_mul,
    Nat.mul_left_comm, Nat.mul_left_comm B] at hk
  exact Nat.le_of_mul_le_mul_left hk (by omega)

theorem block_small (s : Word) (D L h i : Int) (B : Nat)
    (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1) (u : outputSmall s D L h i B) :
    small D (TMLiftStep.den D) (h * dot (row s i) (TMLiftStep.z D L 1))
      (B + 8 * 3^s.length * h.natAbs) := by
  have he := shift_small (D:=D) (h:=h) u (path_error s D L i hD h0 hL)
  have eq (p x : Col) (a : Int) : h*dot p (scale a x) = a*(h*dot p x) := by
    simp only [dot,scale]; grind
  rw [denom_eq s D hD, ← boost_den, eq] at he
  exact cancel_small (boost_pos hD _) he

/-- Integer adjugate elimination. The common denominator need not be a unit. -/
theorem eliminate {D m h : Int} {p q x : Col} {A B : Nat}
    (hp : norm p ≤ A) (hq : norm q ≤ A)
    (hu : small D m (h * dot p x) B) (hv : small D m (h * dot q x) B) :
    small D m (h*det p q*x.1) (2*A*B) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  refine ⟨q.2*u-p.2*v,?_⟩
  rw [show h*det p q*x.1 - m*(q.2*u-p.2*v) =
    q.2*(h*dot p x-m*u) - p.2*(h*dot q x-m*v) by unfold det dot; grind]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _))
  rw [Nat.mul_add, Int.natAbs_mul, Int.natAbs_mul, Nat.mul_left_comm D.toNat,
    Nat.mul_left_comm D.toNat, Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  unfold norm at hp hq
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) hu) (Nat.mul_le_mul (by omega) hv)

theorem determinant_bound (s : Word) (i : Int) :
    (determinant s i).natAbs ≤ 2 * 3^s.length * 3^s.length := by
  have hp := row_bound s i
  have hq := row_bound s (i+1)
  unfold norm at hp hq
  unfold determinant det
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.two_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
    (Nat.mul_le_mul (by omega) (by omega))

/-- Two adjacent small output residues force a nonzero odd-determinant
multiple of the starting square to be close to an integer. -/
theorem aligned (s : Word) (D L h i : Int) (B : Nat)
    (hs : 1 ≤ s.length) (hD : 2 ≤ D) (h0 : 0 ≤ L) (hL : L ≤ D-1)
    (u : outputSmall s D L h i B) (v : outputSmall s D L h (i+1) B) :
    ¬ 2 ∣ determinant s i ∧
    small D (TMLiftStep.den D) (h*determinant s i*L^2)
      (2 * 3^s.length * (B + 8*3^s.length*h.natAbs)) := by
  refine ⟨det_odd s i hs,?_⟩
  have he := eliminate (row_bound s i) (row_bound s (i+1))
    (block_small s D L h i B hD h0 hL u)
    (block_small s D L h (i+1) B hD h0 hL v)
  simpa only [TMLiftStep.z,Int.one_mul,determinant] using he

end TMAligned
