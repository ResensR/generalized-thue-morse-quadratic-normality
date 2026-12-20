import TMCopies
import TMAligned
import TMRetain

/-! Pull an arbitrary integer frequency through a finite physical path. -/
namespace TMRowObserve
open TMSelector TMKernel TMPositiveRun TMConcrete
open TMGeometry (det block rowStep rows)
open TMContraction (norm)
open TMError (scale add)
open TMOrbit (observed)
open TMAligned (dot small)
open TMProduct TMPhysical TMSegment TMDiscard

private theorem dot_bound (p x : Col) :
    (dot p x).natAbs ≤ TMContraction.norm p * TMError.norm x := by
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul]
  unfold TMContraction.norm TMError.norm
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
    (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

/-- The exact scalar identity for one step with a modular carry. -/
private theorem step_error (a c : Bool) (p x y δ : Col) (m : Int)
    (hc : TMCrossing.Cong m (add (step a c y) δ) x) :
    ∃ t : Int, dot p x - dot (rowStep a c p) y - m*t = dot p δ := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hc
  refine ⟨-(p.1*u + p.2*v), ?_⟩
  cases a <;> cases c <;>
    simp [step,rowStep,TMGeometry.coeff,add,dot] at hu hv ⊢ <;> grind

variable (p : Col)

def readRow (p : Col) (s w : Word) (j : Nat) :=
  rows ((s.zip w).take j).reverse p

private theorem readRow_succ {s w : Word} (hw : w.length = s.length)
    {j : Nat} (hj : j < s.length) :
    readRow p s w (j+1) = rowStep s[j] (w[j]?.getD false) (readRow p s w j) := by
  have ht : j < (s.zip w).length := by simpa [hw] using hj
  unfold readRow
  rw [List.take_succ_eq_append_getElem ht, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.getElem_zip,
    List.getElem?_eq_getElem (by omega : j < w.length)]
  rfl

private theorem readRow_bound (s w : Word) (j : Nat) : TMContraction.norm (readRow p s w j) ≤ 3^j * TMContraction.norm p := by
  have h := TMDiscard.norm_growth ((s.zip w).take j).reverse p
  rw [List.length_reverse, List.length_take] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)))

theorem prefix_error {s w : Word} {m d : Nat} {X : Obs} {δ : Nat → Col}
    (hw : w.length = s.length)
    (dyn : TMOrbit.Dynamics m s w X δ) (hb : TMError.LocalBound (s.zip w) δ d)
    (j : Nat) (hj : j ≤ s.length) :
    ∃ t : Int, (dot p (X 0 w) - dot (readRow p s w j) (observed X w j) - (m:Int)*t).natAbs
      ≤ 3^j*TMContraction.norm p*d := by
  induction j with
  | zero => exact ⟨0, by simp [readRow,rows,dot,observed]⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih (by omega)
    obtain ⟨u,hu⟩ := step_error _ _ (readRow p s w j) _ _ _ _ (dyn j hj)
    have hj' : j < (s.zip w).length := by simp [hw]; omega
    have hd := hb j hj'
    have hd' : TMError.norm (δ j) ≤ d := by split at hd <;> omega
    have hδ := Nat.le_trans (dot_bound (readRow p s w j) (δ j))
      (Nat.mul_le_mul (readRow_bound p _ _ _) hd')
    refine ⟨t+u, ?_⟩
    rw [readRow_succ p hw hj]
    have ha := Int.natAbs_add_le
      (dot p (X 0 w) - dot (readRow p s w j) (observed X w j) - (m:Int)*t)
      (dot (readRow p s w j) (δ j))
    rw [← hu] at ha
    rw [show ∀ a b c d e : Int, (a-b-d)+(b-c-e) = a-c-(d+e) from
        fun _ _ _ _ _ => by omega, ← Int.mul_add] at ha
    apply Nat.le_trans ha
    rw [hu, Nat.pow_succ', Nat.mul_assoc 3, Nat.mul_assoc 3]
    omega


theorem approximate {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k l : ℕ)
    {i R : ℕ} (hi : i ≤ 2^k) (hR : 0 < R) (hri : R ≤ i) (w : List Bool)
    (hw : w.length=l) :
    let u := act (segment ε k l) w p
    ∃ t : ℤ, R * (dot p (point b ε (k+l) (i+offset k w)) -
        dot u (scale (boost (X b k) l) (point b ε k i)) -
        (modulus b (k+l):ℤ)*t).natAbs ≤ 3^l * TMContraction.norm p * (8*modulus b (k+l)) := by
  let s := segment ε k l
  let r := (b:ℤ)^(2^k-i)
  have hs : s.length=l := length_segment ε k l
  have hx := X_ge hb k
  have hl := L_strict hb ε k
  have hr : (R:ℤ)*r ≤ X b k := by
    have h1 : R ≤ b^i := hri.trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))
    have h2 : (R:ℤ) ≤ (b:ℤ)^i := by exact_mod_cast h1
    unfold X r
    apply le_trans (mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℤ) ≤ (b:ℤ)^(2^k-i)))
    rw [← pow_add,Nat.add_sub_of_le hi]
  have hw' := hw.trans hs.symm
  obtain ⟨δ,hδ,bd⟩ := local_obs s (X b k) (L b ε k) r R (by omega) hl.1.le hl.2
    (by unfold r; positivity) hR hr w hw'
  obtain ⟨t,ht⟩ := prefix_error p hw' hδ bd s.length le_rfl
  have hz : (s.zip w).length ≤ s.length := by simp
  unfold observed readRow at ht
  rw [List.drop_eq_nil_of_le hw'.le,input,output,List.take_of_length_le hz,denom,hs,
    height_eq,show amplitude (X b k) (L b ε k) s = L b ε (k+l) from amplitude_eq b ε k l,
    show index (X b k) r w = (b:ℤ)^(2^(k+l)-(i+offset k w)) by
      simpa [hw] using index_eq b hi w] at ht
  refine ⟨t, (Nat.mul_le_mul_left R ht).trans ?_⟩
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)


private theorem cancel_small {a D m x : Int} {B : Nat} (ha : 0 < a)
    (hs : small D (a*m) (a*x) B) : small D m x B := by
  obtain ⟨k,hk⟩ := hs
  refine ⟨k,?_⟩
  rw [Int.mul_assoc, ← Int.mul_sub, Int.natAbs_mul, Int.natAbs_mul,
    Nat.mul_left_comm, Nat.mul_left_comm B] at hk
  exact Nat.le_of_mul_le_mul_left hk (by omega)

theorem transfer {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k l : ℕ)
    {i R : ℕ} (hi : i ≤ 2^k) (hR : 0 < R) (hri : R ≤ i) (w : List Bool)
    (hw : w.length=l)
    (hu : small R (modulus b (k+l)) (dot p (point b ε (k+l) (i+offset k w))) 1) :
    small R (modulus b k) (dot (act (segment ε k l) w p) (point b ε k i))
      (1+8*(3^l*TMContraction.norm p)) := by
  obtain ⟨t,ht⟩ := approximate p hb ε k l hi hR hri w hw
  obtain ⟨a,ha⟩ := hu
  have hx := X_ge hb k
  apply cancel_small (boost_pos (D:=X b k) (by omega) l)
  have hm : boost (X b k) l * (modulus b k:ℤ) = (modulus b (k+l):ℤ) := by
    rw [modulus,modulus,Int.toNat_of_nonneg (show 0 ≤ TMLiftStep.den (X b k) from sq_nonneg _),
      Int.toNat_of_nonneg (show 0 ≤ TMLiftStep.den (X b (k+l)) from sq_nonneg _),boost_den,height_eq]
  have hscale (u x : Col) (z : ℤ) : z * dot u x = dot u (scale z x) := by
    simp only [dot,scale]; ring
  rw [hm,hscale]
  refine ⟨a-t,?_⟩
  have eq (x y m : ℤ) : y-m*(a-t)=(x-m*a)-(x-y-m*t) := by ring
  rw [eq (dot p (point b ε (k+l) (i+offset k w)))]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _))
  rw [Nat.mul_add,Int.natAbs_natCast,Nat.add_mul]
  rw [Int.natAbs_natCast] at ha
  apply Nat.add_le_add ha
  rw [Int.toNat_natCast]
  exact ht.trans_eq (by ring)
end TMRowObserve
