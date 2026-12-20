import TMCrossing
import TMError

/-!
# Suffix observations, local errors and the lifted trajectory of §5.2

Write the signs and choices in product order. Level i, indexed from zero,
sends the observation at i+1 to the observation at i, up to the integer
correction δ i and a multiple of the common denominator N. Both the
correction and the initial error may depend on the entire path. Only the
observations themselves have to be suffix functions.

Divisibility by 2^length is a choice of common denominator. We use the
explicit inverse recursion from TMError to construct integral lifted errors.
At positive steps the coordinate sum doubles modulo N. Thus the sum test
inside a run follows from the local dynamics and its local error estimate.
-/

namespace TMOrbit
open TMSelector TMKernel TMPositiveRun TMCrossing
open TMError (Recurrence LocalBound norm add corrected)

def observed (X : Obs) (w : Word) (i : Nat) := X i (w.drop i)

def Dynamics (N : Int) (s w : Word) (X : Obs) (δ : Nat → Col) : Prop :=
  ∀ i (hi : i < s.length), Cong N
    (add (step s[i] (w[i]?.getD false) (observed X w (i+1))) (δ i)) (observed X w i)

private def unscale (N : Int) (p : Col) : Col := (p.1 / N, p.2 / N)

private theorem rescale {M : Int} {p : Col} (h : Div M p) :
    TMError.scale M (unscale M p) = p :=
  Prod.ext (Int.mul_ediv_cancel' h.1) (Int.mul_ediv_cancel' h.2)

theorem zip_length {s w : Word} (hw : w.length = s.length) :
    (s.zip w).length = s.length := by simp [hw]

/-- Take a common denominator making the initial and local error numerators
divisible by 2^length. The errors after inversion need not remain divisible. -/
theorem exists_errors (s w : Word) (hw : w.length = s.length) (e₀ : Col)
    (δ : Nat → Col) (h₀ : Div ((2:Int)^s.length) e₀)
    (hδ : ∀ i, i < s.length → Div ((2:Int)^s.length) (δ i)) :
    ∃ E, E 0 = e₀ ∧ Recurrence (s.zip w) E δ := by
  let M := (2:Int)^s.length
  let p := unscale M e₀
  let d := fun i => unscale M (δ i)
  refine ⟨TMError.liftErrors (s.zip w) p d, ?_, ?_⟩
  · rw [TMError.lift_initial, zip_length hw]
    exact rescale h₀
  · intro i hi
    have hi' : i < s.length := by simpa [zip_length hw] using hi
    have he : TMError.scale ((2:Int)^(s.zip w).length) (d i) = δ i := by
      rw [zip_length hw]
      exact rescale (hδ i hi')
    have hr := TMError.lift_recurrence (s.zip w) p d i hi
    exact hr.trans (congrArg (add _) he)

/-- The local signed correction has the same orientation in the two recursions.
Consequently it cancels when we pass to the corrected observations. -/
theorem exact_trajectory {s w : Word} {N : Int} {X : Obs} {E δ : Nat → Col}
    (hw : w.length = s.length) (dyn : Dynamics N s w X δ)
    (hr : Recurrence (s.zip w) E δ)
    (hzero : Div N (add (observed X w 0) (E 0))) :
    Traj N s w s.length (corrected (observed X w) E) := by
  refine ⟨hzero, ?_⟩
  intro i hi
  have hi' : i < (s.zip w).length := by rw [zip_length hw]; exact hi
  have hw' : i < w.length := by omega
  have he := hr i hi'
  rw [List.getElem_zip] at he
  have h := dyn i hi
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hw',
    Option.getD_some] at h ⊢
  exact TMError.y_step h he

theorem radius_near {X : Obs} {w : Word} {E : Nat → Col} {D : Int}
    (pos : D > 0) (W i : Nat) (he : 16 * norm (E i) ≤ 3 * D.natAbs) :
    Near D W (observed X w i) (corrected (observed X w) E i) :=
  TMError.near_corrected (period D W) D pos (observed X w i) (E i) he

theorem prefix_near {s w : Word} {X : Obs} {E δ : Nat → Col} {D : Int} {d : Nat}
    (pos : D > 0) (W : Nat) (hw : w.length = s.length)
    (hr : Recurrence (s.zip w) E δ) (hd : LocalBound (s.zip w) δ d)
    (i : Nat) (hi : i ≤ s.length)
    (hprefix : 8 * (TMError.adj ((s.zip w).take i) * norm (E 0)) ≤ 2^i * D.natAbs)
    (hbudget : 16 * (TMError.negatives (s.zip w) i * d) ≤ D.natAbs) :
    Near D W (observed X w i) (corrected (observed X w) E i) :=
  radius_near pos W i (TMError.rounding_radius hr hd i (by rwa [zip_length hw]) hprefix hbudget)

/-- A positive step has zero local error, so the scalar doubling law
holds on the observed path even when the corrected path is not known. -/
theorem sum_doubles {s w : Word} {N : Int} {X : Obs} {δ : Nat → Col} {d : Nat}
    (hw : w.length = s.length) (dyn : Dynamics N s w X δ)
    (hd : LocalBound (s.zip w) δ d) (i : Nat) (hi : i < s.length)
    (hpos : s[i] = false) :
    ∃ t : Int, sum (observed X w i) = 2 * sum (observed X w (i+1)) + N*t := by
  have hi' : i < (s.zip w).length := by rw [zip_length hw]; exact hi
  have hb := hd i hi'
  simp only [List.getElem_zip, hpos, Bool.false_eq_true, ↓reduceIte, norm] at hb
  have hz : δ i = (0,0) := by apply Prod.ext <;> simp <;> omega
  have h := dyn i hi
  rw [hpos,hz] at h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  refine ⟨-(u+v), ?_⟩
  cases hbit : w[i]?.getD false <;> simp [hbit, step, add, sum] at hu hv ⊢ <;> grind

/-- A block may start with a negative sign. Only its internal transitions,
from i+1 to i for a ≤ i < b, need to be positive. -/
theorem run_doubles {D N : Int} {a b : Nat} {s : Word} {X : Obs} {d : Nat}
    (hb : b ≤ s.length) (hmod : 2*D ∣ N)
    (hpos : ∀ i (hi : i < s.length), a ≤ i → i < b → s[i] = false)
    (hpath : ∀ w : Word, w.length = s.length →
      ∃ δ, Dynamics N s w X δ ∧ LocalBound (s.zip w) δ d) :
    doubles D a b s.length X := by
  intro x z hx hz i hai hib
  have hi : i < s.length := by omega
  have hw : (x ++ z).length = s.length := by rw [List.length_append]; omega
  obtain ⟨δ,dyn,hd⟩ := hpath (x ++ z) hw
  obtain ⟨t,ht⟩ := sum_doubles hw dyn hd i hi (hpos i hi hai hib)
  obtain ⟨k,hk⟩ := hmod
  refine ⟨k*t,?_⟩
  unfold observed at ht
  rw [List.drop_append_of_le_length (by omega : i ≤ x.length),
      List.drop_append_of_le_length (by omega : i+1 ≤ x.length), hk, Int.mul_assoc (2*D)] at ht
  exact ht

/-- One pathwise certificate for all run thresholds at the same denominator.
The initial lift e₀ need only cancel the observed terminal difference modulo N.
No smallness condition on e₀ is needed until using the numerical prefix bound.
The exact trajectory is independent of the subsequently requested grid depth. -/
theorem corrected_orbit {s w : Word} {X : Obs} {N : Int} {e₀ : Col}
    {δ : Nat → Col} {d : Nat}
    (hw : w.length = s.length) (dyn : Dynamics N s w X δ)
    (hd : LocalBound (s.zip w) δ d)
    (h₀ : Div ((2:Int)^s.length) e₀)
    (hδ : ∀ i, i < s.length → Div ((2:Int)^s.length) (δ i))
    (hz : Div N (add (observed X w 0) e₀)) :
    ∃ E, E 0 = e₀ ∧ Recurrence (s.zip w) E δ ∧
      Traj N s w s.length (corrected (observed X w) E) ∧
      ∀ (i W : Nat) (D : Int), i ≤ s.length → D > 0 → N = period D W →
        8 * (TMError.adj ((s.zip w).take i) * norm e₀) ≤ 2^i * D.natAbs →
        16 * (TMError.negatives (s.zip w) i * d) ≤ D.natAbs →
        Near D W (X i (w.drop i)) (corrected (observed X w) E i) := by
  obtain ⟨E,he,hr⟩ := exists_errors s w hw e₀ δ h₀ hδ
  subst e₀
  refine ⟨E,rfl,hr,exact_trajectory hw dyn hr hz,?_⟩
  intro i W D hi pos _ hp hb
  exact prefix_near pos W hw hr hd i hi hp hb

end TMOrbit
