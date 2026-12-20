import TMBudget
import TMCrossing
/-!
Group indices by the number of negative signs seen. Include the step
that starts a new group: the doubling law is only used *inside* a group.
The threshold never decreases. At the terminal time we sum over depths.
-/
namespace TMLevels
open TMSelector TMBudget TMPositiveRun TMCrossing TMKernel

def level (s : Word) (j : Nat) := (s.take j).count true

theorem level_mono (s : Word) {i j : Nat} (h : i ≤ j) : level s i ≤ level s j := by
  have hc := List.IsPrefix.count_le true (List.take_prefix i (s.take j))
  rwa [List.take_take, Nat.min_eq_left h] at hc

theorem level_le (s : Word) (i : Nat) : level s i ≤ s.length :=
  Nat.le_trans List.count_le_length (List.take_prefix i s).length_le

theorem stays (s : Word) (i : Nat) (hi : i < s.length)
    (h : level s i = level s (i+1)) : s[i] = false := by
  unfold level at h
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.count_append] at h
  cases e : s[i] <;> simp [e] at h ⊢

theorem least_index (Q : Nat → Prop) (n : Nat) (hn : Q n) :
    ∃ a, a ≤ n ∧ Q a ∧ ∀ i, i < a → ¬ Q i := by
  by_cases h : ∃ i, i < n ∧ Q i
  · obtain ⟨i,hi,hq⟩ := h
    obtain ⟨a,ha,h1,h2⟩ := least_index Q i hq
    exact ⟨a,by omega,h1,h2⟩
  · exact ⟨n,Nat.le_refl _,hn,fun i hi hq => h ⟨i,hi,hq⟩⟩
termination_by n

theorem interval (s : Word) (t j : Nat) (hj : j ≤ s.length) (he : level s j=t) :
    ∃ a b, b ≤ s.length ∧ ∀ i, i ≤ s.length → (level s i=t ↔ a ≤ i ∧ i ≤ b) := by
  obtain ⟨a,ha,he₁,low⟩ := least_index (fun i => level s i=t) j he
  obtain ⟨k,hk,he₂,high⟩ := least_index (fun i => level s (s.length-i)=t)
    (s.length-j) (by rw [show s.length-(s.length-j)=j by omega]; exact he)
  refine ⟨a,s.length-k,by omega,?_⟩
  intro i hi
  constructor
  · intro ei
    have u : ¬i<a := fun h => low i h ei
    have v : ¬s.length-i<k := by
      intro h
      apply high _ h
      rw [show s.length-(s.length-i)=i by omega]
      exact ei
    omega
  · rintro ⟨ai,ib⟩
    have := level_mono s ai
    have := level_mono s ib
    change level s a=t at he₁
    change level s (s.length-k)=t at he₂
    omega

/-- D k is one numerator unit at grid depth k+1 on a common denominator N. -/
structure Grid (N : Int) (D : Nat → Nat) (top : Nat) : Prop where
  pos : ∀ k, k ≤ top → 0 < (D k : Int)
  den : ∀ k, k ≤ top → period (D k) k = N
  halve : ∀ k, k < top → (D k : Int)=2*D (k+1)

def grade (V P t : Nat) := V + rise P t

theorem grade_mono (V P : Nat) {i j : Nat} (h : i ≤ j) : grade V P i ≤ grade V P j := by
  unfold grade rise; omega

def UniformCopy (s : Word) (N : Int) (X : Obs) : Prop :=
  ∀ w : Word, w.length=s.length → ∀ i (hi : i < s.length), s[i]=false →
    ∃ t : Int, sum (X i (w.drop i)) = 2*sum (X (i+1) (w.drop (i+1))) + N*t

def atLevel (s : Word) (N : Int) (D : Nat → Nat) (V P : Nat) (X : Obs) (t : Nat) : Ev :=
  fun w => ∃ j Y, j ≤ s.length ∧ level s j = t ∧ Traj N s w s.length Y ∧
    (∀ i, i<j → Div (2*(D (grade V P t) : Int)) (Y i)) ∧
    ¬ Div (2*(D (grade V P t) : Int)) (Y j) ∧
    ∀ i, i ≤ j → level s i=t →
      Near (D (grade V P t)) (grade V P t) (X i (w.drop i)) (Y i)

theorem level_estimate {s : Word} {N : Int} {D : Nat → Nat} {V P : Nat} {X : Obs}
    (grid : Grid N D (grade V P s.length)) (hc : UniformCopy s N X)
    (t : Nat) (ht : t < s.length+1) :
    2^(V+1+rise P t) * count s.length (atLevel s N D V P X t) ≤ 2^s.length := by
  let W := grade V P t
  have hW : W ≤ grade V P s.length := grade_mono V P (by omega)
  by_cases ex : ∃ j, j ≤ s.length ∧ level s j=t
  · obtain ⟨j,hj,he⟩ := ex
    obtain ⟨a,b,hb,hiff⟩ := interval s t j hj he
    have hd : doubles (D W) a b s.length X := by
      intro x z hx hz i ha hi
      have hi' : i<s.length := by omega
      have u := (hiff i (by omega)).mpr ⟨ha,by omega⟩
      have v := (hiff (i+1) (by omega)).mpr ⟨by omega,hi⟩
      obtain ⟨k,hk⟩ := hc (x++z) (by rw [List.length_append]; omega) i hi'
        (stays s i hi' (u.trans v.symm))
      unfold atPos
      rw [List.drop_append_of_le_length (by omega : i ≤ x.length),
        List.drop_append_of_le_length (by omega : i+1 ≤ x.length)] at hk
      obtain ⟨m,hm⟩ := twice_dvd_period (D W) W
      rw [grid.den W hW] at hm
      exact ⟨m*k,by rw [hk,hm,Int.mul_assoc]⟩
    rw [show V+1+rise P t=W+1 by unfold W grade; omega]
    apply Nat.le_trans _ (crossing_bound (D W) (grid.pos _ hW) a b W s hb X hd)
    apply Nat.mul_le_mul_left
    apply count_mono
    rintro w _ ⟨i,Y,hi,ei,hy,prev,no,near⟩
    obtain ⟨ai,ib⟩ := (hiff i hi).mp ei
    refine ⟨i,Y,ai,ib,?_,prev,no,fun l hl li => near l li
      ((hiff l (by omega)).mpr ⟨hl,by omega⟩)⟩
    rw [grid.den W hW]
    exact ⟨hy.1,fun k hk => hy.2 k (by omega)⟩
  · apply Nat.le_trans _ (Nat.zero_le _)
    rw [← Nat.zero_mul (2^s.length)]
    apply total_budget
    intro w _
    have hh : ¬atLevel s N D V P X t w := by
      rintro ⟨j,_,hj,he,_⟩
      exact ex ⟨j,hj,he⟩
    simp [indicator,hh]

end TMLevels
