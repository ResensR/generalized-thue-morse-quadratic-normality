import Std

/-!
Section 5.2. Counts for arbitrary sign schedules, not bounded-depth tests.
A point is represented by an integral column divided by 2^v.  The schedule
lists the innermost matrix first, i.e. the order of application to a column.
A true sign denotes -2. Choices false and true denote A and B.
-/
namespace TMKernel
abbrev Col := Int × Int

def step (neg branch : Bool) (p : Col) : Col :=
  let a : Int := if neg then -2 else 2
  if branch then (p.1, p.1 + a * p.2) else (a * p.1 + p.2, p.2)

def mixed (p : Col) : Prop := p.1 % 2 ≠ p.2 % 2

def bothOdd (p : Col) : Prop := p.1 % 2 = 1 ∧ p.2 % 2 = 1

def twice (p : Col) : Col := (2*p.1, 2*p.2)

def killed (v : Nat) (p : Col) : Prop :=
  (2:Int)^v ∣ p.1 ∧ (2:Int)^v ∣ p.2

def hits : List Bool → Nat → Col → Nat
  | [], v, p => if (2:Int)^v ∣ p.1 ∧ (2:Int)^v ∣ p.2 then 1 else 0
  | a :: rest, v, p =>
    hits rest v (step a false p) + hits rest v (step a true p)

theorem mixed_sum (p : Col) (h : mixed p) : (p.1+p.2)%2 = 1 := by
  unfold mixed at h
  omega

theorem step_twice (a c : Bool) (p : Col) :
    step a c (twice p) = twice (step a c p) := by
  cases a <;> cases c <;> simp [twice, step, Prod.ext_iff] <;> omega

theorem hits_twice (s : List Bool) (v : Nat) (p : Col) :
    hits s (v+1) (twice p) = hits s v p := by
  induction s generalizing p with
  | nil =>
    have hp : (2:Int)^(v+1) = 2*2^v := by rw [Int.pow_succ, Int.mul_comm]
    simp only [hits, twice, hp, Int.mul_dvd_mul_iff_left (by decide : (2:Int) ≠ 0)]
  | cons a s ih => simp only [hits, step_twice, ih]

theorem no_hit (v : Nat) (p : Col) (h : p.1 % 2 = 1 ∨ p.2 % 2 = 1) :
    hits [] (v+1) p = 0 := by
  have d : (2:Int) ∣ (2:Int)^(v+1) := by
    rw [Int.pow_succ, Int.mul_comm]; exact Int.dvd_mul_right _ _
  simp only [hits]
  split
  · next hp =>
      have u := Int.dvd_trans d hp.1
      have w := Int.dvd_trans d hp.2
      omega
  · rfl

theorem hits_odd (s : List Bool) (v : Nat) (p : Col) (h : bothOdd p) :
    hits s (v+1) p = 0 := by
  induction s generalizing p with
  | nil => exact no_hit v p (Or.inl h.1)
  | cons a s ih =>
    have h' (c : Bool) : bothOdd (step a c p) := by
      unfold bothOdd at *
      cases a <;> cases c <;> simp [step] <;> omega
    rw [hits, ih _ (h' false), ih _ (h' true)]

theorem one_good (a : Bool) (p : Col) (h : mixed p) :
    ∃ (c : Bool) (q : Col), step a c p = twice q ∧ mixed q ∧
      bothOdd (step a (!c) p) := by
  unfold mixed at h
  by_cases he : p.2 % 2 = 0
  · refine ⟨false, ((step a false p).1 / 2, p.2 / 2), ?_⟩
    cases a <;> simp [step, twice, mixed, bothOdd, Prod.ext_iff] <;> omega
  · refine ⟨true, (p.1 / 2, (step a true p).2 / 2), ?_⟩
    cases a <;> simp [step, twice, mixed, bothOdd, Prod.ext_iff] <;> omega

theorem zero_depth (s : List Bool) (p : Col) :
    hits s 0 p = 2^s.length := by
  induction s generalizing p with
  | nil => simp [hits]
  | cons a s ih =>
    rw [hits, ih, ih, List.length_cons, Nat.pow_succ]
    omega

/-- The exact number is 2^(length-v) for v at most length, zero otherwise. -/
theorem exact_hits (s : List Bool) (v : Nat) (p : Col) (h : mixed p) :
    hits s v p = if v ≤ s.length then 2^(s.length-v) else 0 := by
  induction v generalizing s p with
  | zero => simp [zero_depth]
  | succ v ih =>
    cases s with
    | nil =>
      have ho : p.1 % 2 = 1 ∨ p.2 % 2 = 1 := by unfold mixed at h; omega
      simp [no_hit v p ho]
    | cons a s =>
      obtain ⟨c,q,hs,hq,ho⟩ := one_good a p h
      have bad := hits_odd s v _ ho
      cases c <;> simp only [Bool.not_true, Bool.not_false] at bad <;>
        simp [hits, hs, bad, hits_twice, ih s q hq]

/-- Primitive input (at least one odd numerator) gives the desired bound. -/
theorem scaled_bound (s : List Bool) (v : Nat) (p : Col)
    (h : p.1 % 2 = 1 ∨ p.2 % 2 = 1) :
    2^v * hits s v p ≤ 2^s.length := by
  by_cases hm : mixed p
  · rw [exact_hits s v p hm]
    split
    · next hv => rw [Nat.mul_comm, Nat.pow_sub_mul_pow _ hv]; exact Nat.le_refl _
    · simp
  · have ho : bothOdd p := by unfold bothOdd; unfold mixed at hm; omega
    cases v with
    | zero => simp [zero_depth]
    | succ v => simp [hits_odd s v p ho]

end TMKernel
