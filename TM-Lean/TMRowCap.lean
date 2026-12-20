import TMRowObserve
import TMTag
import TMNearPhase

/-! With a final negative sign, two outer choices reduce a sum
frequency to a nonzero multiple of a mixed row. Only one inner branch
can hit a narrow target, unless the input has a bounded rational tag. -/
noncomputable section
namespace TMRowCap
open TMSelector TMGeometry TMDiscard TMSegment TMPhysical TMAligned TMTag

theorem unique (n : ℕ) (P : List Bool → Prop)
    (h : ∀ w v, w.length=n → v.length=n → P w → P v → w=v) :
    count n P ≤ 1 := by
  induction n generalizing P with
  | zero => simp [count,total,indicator]; split <;> omega
  | succ n ih =>
    have aux (c : Bool) : count n (fun w => P (w++[c])) ≤ 1 := by
      apply ih
      intro w v hw hv h₁ h₂
      simpa using h (w++[c]) (v++[c]) (by simp [hw]) (by simp [hv]) h₁ h₂
    have no (c : Bool) (hn : ¬ ∃ w, w.length=n ∧ P (w++[c])) :
        count n (fun w => P (w++[c])) = 0 := by
      have hz := total_budget n 1 0 (fun w => indicator (P (w++[c]))) (by
        intro w hw
        rw [indicator_of_false (fun hw' => hn ⟨w,hw,hw'⟩)])
      simpa [count] using hz
    change count n (fun w => P (w++[false])) + count n (fun w => P (w++[true])) ≤ 1
    by_cases h₁ : ∃ w, w.length=n ∧ P (w++[false])
    · obtain ⟨w,hw,hw'⟩ := h₁
      rw [no true (by
        rintro ⟨v,hv,hv'⟩
        have h' := h (w++[false]) (v++[true]) (by simp [hw]) (by simp [hv]) hw' hv'
        have := congrArg List.reverse h'
        simp at this),add_zero]
      exact aux _
    · rw [no false h₁,zero_add]
      exact aux _

theorem separated (s w v : List Bool) (hw : w.length=s.length) (hv : v.length=s.length)
    (p : Point) (hu : usable p) (hd : det (act s w p) (act s v p) = 0) : w=v := by
  obtain ⟨a,ha,u,hm,rfl⟩ := hu
  unfold act at hd
  rw [rows_scale,rows_scale] at hd
  have eq (p q : Point) : det (TMError.scale a p) (TMError.scale a q) =
      (a:ℤ)^2 * det p q := by unfold det TMError.scale; ring
  rw [eq] at hd
  have hdet := (mul_eq_zero.mp hd).resolve_left (by positivity)
  have sig (w : List Bool) (hw : w.length=s.length) :
      (s.zip w).reverse.map Prod.fst = s.reverse := by
    rw [List.map_reverse,List.map_fst_zip hw.ge]
  have eq' := row_separation (s.zip w).reverse (s.zip v).reverse _ _ hm hm
    ((sig w hw).trans (sig v hv).symm) (by rw [hdet]; exact dvd_zero _)
  have hv' := congrArg (fun l => l.reverse.map Prod.snd) eq'
  simpa [List.map_snd_zip,hw,hv] using hv'

theorem first_two (h : ℤ) (hh : h ≠ 0) (a : Bool) (w : List Bool) (hw : w.length=2) :
    usable (act [true,a] w (h,h)) := by
  obtain ⟨c,d,rfl⟩ : ∃ c d, w = [c,d] := by
    cases w with
    | nil => simp at hw
    | cons c w =>
      cases w with
      | nil => simp at hw
      | cons d w => simp at hw; subst w; exact ⟨c,d,rfl⟩
  have neg (n : ℤ) (hn : n ≠ 0) : usable (0,n) ∧ usable (n,0) := by
    rcases lt_or_gt_of_ne hn with he|he
    · exact ⟨⟨n.natAbs,by omega,(0,-1),by unfold mixed; decide,by simp [TMError.scale,abs_of_neg he]⟩,
        ⟨n.natAbs,by omega,(-1,0),by unfold mixed; decide,by simp [TMError.scale,abs_of_neg he]⟩⟩
    · exact ⟨⟨n.natAbs,by omega,(0,1),by unfold mixed; decide,by simp [TMError.scale,abs_of_pos he]⟩,
        ⟨n.natAbs,by omega,(1,0),by unfold mixed; decide,by simp [TMError.scale,abs_of_pos he]⟩⟩
  cases c <;> cases d <;> cases a <;> simp [act,rows,rowStep,coeff,← two_mul] <;>
    first | exact (neg _ (by omega)).1 | exact (neg _ (by omega)).2

def A (l : ℕ) (h : ℤ) := 3^l*TMContraction.norm (h,h)
def E (l : ℕ) (h : ℤ) := 2*A l h*(1+8*A l h)

theorem at_most_four {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k l : ℕ) (hl : 2 ≤ l)
    (last : ε (k+l-1) = true) (h : ℤ) (hh : h ≠ 0) {i R : ℕ}
    (hi : i ≤ 2^k) (hR : 0 < R) (hri : R ≤ i)
    (no : ¬ ∃ z ∈ tags (A l h), tagged R (modulus b k) (E l h) z (point b ε k i)) :
    count l (fun w => small R (modulus b (k+l))
      (dot (h,h) (point b ε (k+l) (i+offset k w))) 1) ≤ 4 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
  let s := segment ε k n
  let a := ε (k+n)
  have hs : s.length = n := length_segment ε k n
  have eq : segment ε k (2+n) = [true,a] ++ s := by
    rw [show 2+n=n+1+1 by omega,segment_succ,segment_succ,
      show k+(n+1) = k+(2+n)-1 by omega,last]
    rfl
  rw [TMRetain.count_prefix_first]
  have haux (u : List Bool) (hu : u.length=2) (w : List Bool) (hw : w.length=n) :
      TMContraction.norm (act (segment ε k (2+n)) (u++w) (h,h)) ≤ A (2+n) h := by
    have h' := norm_growth ((segment ε k (2+n)).zip (u++w)).reverse (h,h)
    simpa [A,act,hu,hw] using h'
  apply Nat.le_of_mul_le_mul_left (c:=1) _ (by decide)
  change _ ≤ 1*2^2
  apply total_budget
  intro u hu
  rw [one_mul]
  apply unique
  intro w v hw hv hw' hv'
  have tw := TMRowObserve.transfer (h,h) hb ε k (2+n) hi hR hri (u++w)
    (by simp [hu,hw]) hw'
  have tv := TMRowObserve.transfer (h,h) hb ε k (2+n) hi hR hri (u++v)
    (by simp [hu,hv]) hv'
  have hd : det (act (segment ε k (2+n)) (u++w) (h,h))
      (act (segment ε k (2+n)) (u++v) (h,h)) = 0 := by
    by_contra hne
    exact no (label (haux u hu w hw) (haux u hu v hv) hne tw tv)
  rw [eq,TMRetain.act_append _ _ _ _ _ hu,TMRetain.act_append _ _ _ _ _ hu] at hd
  exact separated s w v (hw.trans hs.symm) (hv.trans hs.symm) _
    (first_two h hh a u hu) hd

end TMRowCap
