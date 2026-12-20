import TMLabel
import TMWindows

/-!
# From the count of negative signs to joint reachability
The scalar label reads the entire available suffix. It is unchanged modulo
2^e when we cut that suffix at the next selected window or reset boundary.
-/
namespace TMExtract

open TMJoint TMWindows TMGeometry TMShear Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

abbrev Label (e k : Nat) := UnitSpace e × OddMat k

def part (s : Nat → Bool) (i j : Nat) := (List.range' i (j-i)).map s

theorem length_part (s : Nat → Bool) (i j : Nat) : (part s i j).length = j-i := by
  simp [part]

theorem part_app (s : Nat → Bool) {i j n : Nat} (h₁ : i ≤ j) (h₂ : j ≤ n) :
    part s i j ++ part s j n = part s i n := by
  have ht := List.range'_append (s:=i) (m:=j-i) (n:=n-j) (step:=1)
  rw [Nat.one_mul,Nat.add_sub_of_le h₁,show j-i+(n-j) = n-i by omega] at ht
  unfold part
  rw [←List.map_append,ht]

theorem part_cons (s : Nat → Bool) {i j : Nat} (h : i < j) :
    part s i j = s i :: part s (i+1) j := by
  unfold part
  rw [show j-i=(j-(i+1))+1 by omega, List.range'_succ,List.map_cons]

theorem part_snoc (s : Nat → Bool) (i : Nat) :
    part s 0 (i+1) = part s 0 i ++ [s i] := by
  simp [part,List.range'_1_concat]

def labelAt (s : Nat → Bool) (e k n i : Nat) : Label e k :=
  ((TMScalar.scalar (s i) (part s (i+1) n) : UnitSpace e), TMNormalize.label k (part s 0 i) (s i))

theorem series_extension (w u : List Bool) :
    (2:Int)^w.length ∣ TMScalar.series (w++u)-TMScalar.series w := by
  induction w with
  | nil => simp
  | cons s w ih =>
    obtain ⟨k,hk⟩ := ih
    rw [List.length_cons,Int.pow_succ,List.cons_append,TMScalar.series,TMScalar.series]
    cases s
    · exact ⟨k, by simp [TMScalar.coeff]; grind⟩
    · exact ⟨-k,by simp [TMScalar.coeff]; grind⟩

theorem scalar_cut (s : Bool) (w u : List Bool) (e : Nat) (hw : e ≤ w.length) :
    (TMScalar.scalar s (w++u) : UnitSpace e) = (TMScalar.scalar s w : UnitSpace e) := by
  have hd : (2:Int)^e ∣ 2^w.length :=
    ⟨2^(w.length-e),by rw [←Int.pow_add,Nat.add_sub_of_le hw]⟩
  have h := Int.dvd_trans hd (series_extension w u)
  have hh : (2:Int)^e ∣ TMScalar.scalar s (w++u)-TMScalar.scalar s w := by
    rw [show TMScalar.scalar s (w++u)-TMScalar.scalar s w = TMScalar.series (w++u)-TMScalar.series w by unfold TMScalar.scalar; omega]
    exact h
  apply Fin.ext
  rw [Lean.Grind.Fin.val_intCast,Lean.Grind.Fin.val_intCast,Int.natCast_pow]
  exact congrArg Int.toNat (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hh))


private theorem oneChunk (s : Nat → Bool) (e k n i j : Nat)
    (he : 4 ≤ e) (hspace : i+2+e ≤ j) (hj : j ≤ n) (hg : Good s i)
    (a b : Label e k) (ha : labelAt s e k n i = a) (hb : labelAt s e k n (i+1) = b) :
    ∃ c : Chunk, e ≤ c.2.length ∧ TMScalar.good (c.1::c.2) ∧ part s i j = signs c ∧
      first c = a.1 ∧ second c = b.1 ∧ TMNormalize.label k (part s 0 i) true = a.2 ∧
      TMNormalize.label k (part s 0 i++[true]) c.1 = b.2 := by
  subst a
  subst b
  refine ⟨(s (i+1),part s (i+2) j),?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [length_part]; omega
  · change TMScalar.good (s (i+1)::part s (i+2) j)
    rcases hg.2 with h | ⟨h,h'⟩
    · rw [h]; trivial
    · rw [h,part_cons s (by omega : i+2 < j),h']; trivial
  · rw [part_cons s (by omega : i < j),part_cons s (by omega : i+1 < j),hg.1]
    rfl
  · simp only [labelAt,first,hg.1]
    rw [←part_app s (by omega : i+1 ≤ j) hj, part_cons s (by omega : i+1 < j)]
    exact (scalar_cut _ _ _ e (by rw [List.length_cons,length_part]; omega)).symm
  · simp only [labelAt,second]
    rw [←part_app s (by omega : i+1+1 ≤ j) hj]
    exact (scalar_cut _ _ _ e (by rw [length_part]; omega)).symm
  · simp only [labelAt,hg.1]
  · simp only [labelAt,part_snoc,hg.1]

private theorem assemble (s : Nat → Bool) (e k n : Nat) (he : 4 ≤ e) (a b : Label e k)
    (starts : List Nat) (hs : Windows s e e (n-e) starts)
    (same : ∀ i ∈ starts, labelAt s e k n i = a ∧ labelAt s e k n (i+1) = b) :
    ∃ cs : List Chunk, cs.length = starts.length ∧
      (∀ c ∈ cs, TMScalar.good (c.1::c.2)) ∧
      part s (starts.headD (n-e)) (n-e) = cs.flatMap signs ∧
      ready a.1 b.1 a.2 b.2 (part s 0 (starts.headD (n-e))) cs := by
  induction starts with
  | nil => exact ⟨[],rfl,by simp,by simp [part],by simp [ready]⟩
  | cons i ts ih =>
    obtain ⟨bound,pair⟩ := hs
    obtain ⟨hij,pr⟩ := List.pairwise_cons.mp pair
    obtain ⟨_,hi,hg⟩ := bound i List.mem_cons_self
    let j := ts.headD (n-e)
    have hr : i+2+e ≤ j ∧ j ≤ n-e := by
      unfold j
      cases ts with
      | nil => exact ⟨hi,Nat.le_refl _⟩
      | cons t us =>
        change i+2+e ≤ t ∧ t ≤ n-e
        have := (bound t (by simp)).2.1
        exact ⟨hij t List.mem_cons_self,by omega⟩
    obtain ⟨cs,hlen,good,flat,ready'⟩ := ih ⟨fun z hz => bound z (by simp [hz]),pr⟩
      (fun z hz => same z (by simp [hz]))
    obtain ⟨ha,hb⟩ := same i List.mem_cons_self
    obtain ⟨c,hw,hgood,hpart,hf,hs,hP,hQ⟩ := oneChunk s e k n i j he hr.1 (by omega) hg a b ha hb
    refine ⟨c::cs,by simp [hlen],?_,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨hgood,good⟩
    · rw [List.flatMap_cons,←flat,←hpart]
      exact (part_app s (by omega : i ≤ j) hr.2).symm
    · refine ⟨hw,hf,hs,hP,hQ,?_⟩
      rw [←hpart, List.headD_cons,part_app s (Nat.zero_le i) (by omega : i ≤ j)]
      exact ready'

/-- The selected windows become contiguous chunks through the insertion of
all-A padding. Every start sees the same pair of both kinds of label. -/
theorem extract (s : Nat → Bool) (e k n : Nat) (he : 4 ≤ e)
    (many : 2*e+(e+3)*(2^e*(2*k+1)^4)^3 ≤ negatives s n) :
    ∃ (pre tail : List Bool) (r : Chunk) (cs : List Chunk),
      e ≤ pre.length ∧ tail.length = e ∧ (r::cs).length = 2^e*(2*k+1)^4 ∧
      e ≤ r.2.length ∧ TMScalar.good (r.1::r.2) ∧
      (List.range n).map s = pre ++ (r::cs).flatMap signs ++ tail ∧
      ready (first (e:=e) r) (second r) (TMNormalize.label k pre true)
        (TMNormalize.label k (pre++[true]) r.1) pre (r::cs) := by
  have pos : 0 < 2^e*(2*k+1)^4 := Nat.mul_pos (Nat.two_pow_pos e) (Nat.pow_pos (by omega))
  obtain ⟨a,_,b,_,starts,hlen,hw,hs⟩ := repeated_windows s e n _ (labelAt s e k n)
    (TMLabel.labels e k) (Nat.le_of_eq (TMLabel.labels_length e k)) pos
    (fun i _ => TMLabel.cover e k _) many
  obtain ⟨cs,hc,good,flat,hr⟩ := assemble s e k n he a b starts hw hs
  cases starts with
  | nil => simp at hlen; omega
  | cons i ts =>
    obtain ⟨hi,hj,_⟩ := hw.1 i List.mem_cons_self
    cases cs with
    | nil => simp at hc
    | cons r cs =>
      simp only [List.headD_cons] at hr flat
      have hz := hr
      rw [ready] at hz
      obtain ⟨hw,hf,hs,hP,hQ,_⟩ := hz
      refine ⟨part s 0 i,part s (n-e) n,r,cs,?_,?_,hc.trans hlen,hw,
        good r List.mem_cons_self,?_,?_⟩
      · rw [length_part]; omega
      · rw [length_part]; omega
      · rw [←flat,part_app s (Nat.zero_le i) (by omega : i ≤ n-e),
          part_app s (Nat.zero_le (n-e)) (Nat.sub_le n e)]
        simp [part,List.range_eq_range']
      · rw [hf,hs,hP,hQ]
        exact hr

private theorem pass_forwards (w : List Bool) (p : Point) :
    forwards (pass w) p = TMScalar.runA w p := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    change forwards ([(s,false)] ++ pass w) p = _
    rw [forwards,List.reverse_append,TMCompat.rows_append]
    exact ih _

private theorem odd_axis {p : Point} {e : Nat} {y : Int}
    (he : 1 ≤ e) (hp : mixed p) (ha : TMScalar.axis e p y) : y%2 = 1 := by
  have hd : (2:Int) ∣ 2^e := by
    refine ⟨2^(e-1),?_⟩
    rw [Int.mul_comm,←Int.pow_succ, show (e-1).succ=e by omega]
  have hx := Int.dvd_trans hd ha.1
  have hy := Int.dvd_trans hd ha.2
  unfold mixed at hp
  omega

/-- A single split and one family of separated vertical residues work for all
odd-part targets. The displayed word includes the initial all-A reset. -/
theorem axis_reach (s : Nat → Bool) (e k n : Nat) (he : 4 ≤ e)
    (many : 2*e+(e+3)*(2^e*(2*k+1)^4)^3 ≤ negatives s n)
    (p : Point) (hp : mixed p) :
    ∃ (ss tail : List Bool) (f : Nat → UnitSpace e),
      (List.range n).map s = ss ++ tail ∧ tail.length = e ∧
      (∀ i j, i < j → j < 2^(e-3) → f i ≠ f j) ∧
      ∀ i, i < 2^(e-3) → ∀ X : OddMat k, det X = 1 →
      ∃ w : Word, w.map Prod.fst = ss ∧ TMNormalize.normalized k w = X ∧
        ∃ y : Int, TMScalar.axis e (forwards w p) y ∧ (y : UnitSpace e) = f i ∧ y%2 = 1 := by
  obtain ⟨pre,tail,r,cs,hp₁,ht,hlen,hr,hg,hpart,hready⟩ := extract s e k n he many
  obtain ⟨u,hu,ha⟩ := TMScalar.reset pre e (by omega) hp₁ p hp
  refine ⟨pre ++ (r::cs).flatMap signs,tail,fun i => first r ^ i * (u : UnitSpace e),
    hpart,ht,?_,?_⟩
  · exact separated e (r.1::r.2) u he (by rw [List.length_cons]; omega) hg hu
  intro i hi X hx
  have hs : (pass pre).map Prod.fst = pre := by simp [pass,Function.comp_def]
  obtain ⟨Y,hy,hY⟩ := TMLabel.from_prefix k (pass pre) X hx
  obtain ⟨w,hw,hn,y,haxis,hv⟩ := full_reach e k he pre r hr hg (pass pre) (r::cs)
    (by rw [hs]; exact hready) (Nat.le_of_eq hlen.symm) _ u ha hu i hi Y hy
  have hz : TMScalar.axis e (forwards (pass pre ++ w) p) y := by
    rw [← pass_forwards] at haxis
    rw [forwards,List.reverse_append,TMCompat.rows_append]
    exact haxis
  refine ⟨pass pre ++ w,?_,hn.trans hY,y,hz,hv,?_⟩
  · rw [List.map_append,hs,hw]
  · exact odd_axis (by omega) (row_mixed _ p hp) hz

end TMExtract
