import Std

/-!
# Suffix selection and binary path counting

A path has n bits in matrix-product order. At a positive run [a,b], the
first test that fires depends only on the suffix after b. At the selected
position j the candidate may use *all* the bits after j, including the
unrevealed part of the run. The first j bits form its killing prefix.

The theorem `first_trigger_block` charges a single probability budget C/D
to the entire run. No independence after conditioning on success, or on
estimates for the prefix, is assumed. All counts are unnormalized. No
positive denominator is needed for these cross-multiplied inequalities.

The geometric input identifying the first trigger and the algebraic
fixed-candidate prefix count are explicit hypotheses. This file proves
the combinatorial counting step, not the underlying torus estimates.
-/

namespace TMSelector

abbrev Word := List Bool

/-- Sum a function over all binary words of exactly n bits, once per word. -/
def total : Nat → (Word → Nat) → Nat
  | 0, f => f []
  | n+1, f => total n (fun x => f (x ++ [false])) +
              total n (fun x => f (x ++ [true]))

noncomputable def indicator (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

noncomputable def count (n : Nat) (E : Word → Prop) : Nat :=
  total n (fun x => indicator (E x))

theorem indicator_of_true {P : Prop} (h : P) : indicator P = 1 := by
  simp [indicator, h]

theorem indicator_of_false {P : Prop} (h : ¬ P) : indicator P = 0 := by
  simp [indicator, h]

/-- First fix the last l bits, then sum the first k bits. -/
theorem total_append (k l : Nat) (f : Word → Nat) :
    total (k + l) f = total l (fun v => total k (fun u => f (u ++ v))) := by
  induction l generalizing f with
  | zero => simp [total]
  | succ l ih =>
    rw [Nat.add_succ, total, total, ih, ih]
    simp only [List.append_assoc]

theorem total_mono (n : Nat) (f g : Word → Nat)
    (h : ∀ x, x.length = n → f x ≤ g x) : total n f ≤ total n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [total, total]
    apply Nat.add_le_add
    · apply ih
      intro x hx
      exact h _ (by simp [hx])
    · apply ih
      intro x hx
      exact h _ (by simp [hx])

theorem count_mono (n : Nat) {E F : Word → Prop}
    (h : ∀ x, x.length = n → E x → F x) : count n E ≤ count n F := by
  apply total_mono
  intro x hx
  by_cases he : E x
  · rw [indicator_of_true he, indicator_of_true (h x hx he)]
    exact Nat.le_refl _
  · rw [indicator_of_false he]
    exact Nat.zero_le _

/-- A common bound on each outer summand gives a uniform counting bound. -/
theorem total_budget (n D C : Nat) (f : Word → Nat)
    (h : ∀ x, x.length = n → D * f x ≤ C) :
    D * total n f ≤ C * 2^n := by
  induction n generalizing f with
  | zero => simpa [total] using h [] rfl
  | succ n ih =>
    rw [total, Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    apply Nat.add_le_add
    · apply ih
      intro x hx
      exact h _ (by simp [hx])
    · apply ih
      intro x hx
      exact h _ (by simp [hx])

/-- A bound for every fixed candidate also works if the candidate depends
only on the last l bits and the hit test uses only the first j bits. -/
theorem suffix_candidate {α : Type} (j l D C : Nat)
    (E : Word → Prop) (cand : Word → α) (hit : α → Word → Prop)
    (hfixed : ∀ x, D * count j (hit x) ≤ C * 2^j)
    (hcover : ∀ p t : Word, p.length = j → t.length = l →
      E (p ++ t) → hit (cand t) p) :
    D * count (j + l) E ≤ C * 2^(j + l) := by
  rw [count, total_append, Nat.pow_add, ← Nat.mul_assoc]
  apply total_budget
  intro t ht
  have hc : count j (fun p => E (p ++ t)) ≤ count j (hit (cand t)) := by
    apply count_mono
    intro p hp he
    exact hcover p t hp ht he
  exact Nat.le_trans (Nat.mul_le_mul_left D hc) (hfixed _)

/-- The first true test in an inclusive interval, in increasing index order. -/
def First (a b : Nat) (test : Nat → Prop) (j : Nat) : Prop :=
  a ≤ j ∧ j ≤ b ∧ test j ∧ ∀ i, a ≤ i → i < j → ¬ test i

theorem first_unique {a b i j : Nat} {test : Nat → Prop}
    (hi : First a b test i) (hj : First a b test j) : i = j := by
  obtain ⟨hai, _, hit, beforeI⟩ := hi
  obtain ⟨haj, _, hjt, beforeJ⟩ := hj
  by_cases h : i < j
  · exact False.elim (beforeJ i hai h hit)
  by_cases h' : j < i
  · exact False.elim (beforeI j haj h' hjt)
  omega

/-- The test list is determined by z, the suffix strictly after b.
The candidate is allowed to depend on j and the entire suffix after j.
The event E may involve all n bits. In particular it is not required to
be independent of any part of the path. -/
theorem first_trigger_block {α : Type} (a b n D C : Nat) (hbn : b ≤ n)
    (E : Word → Prop) (test : Word → Nat → Prop)
    (cand : Nat → Word → α) (hit : Nat → α → Word → Prop)
    (hfixed : ∀ j, a ≤ j → j ≤ b → ∀ x, D * count j (hit j x) ≤ C * 2^j)
    (hcover : ∀ x z : Word, x.length = b → z.length = n - b →
      E (x ++ z) → ∃ j, First a b (test z) j ∧
        hit j (cand j (x.drop j ++ z)) (x.take j)) :
    D * count n E ≤ C * 2^n := by
  have hb : b + (n - b) = n := by omega
  rw [← hb, count, total_append, Nat.pow_add, ← Nat.mul_assoc]
  apply total_budget
  intro z hz
  change D * count b (fun x => E (x ++ z)) ≤ C * 2^b
  by_cases fire : ∃ j, First a b (test z) j
  · obtain ⟨j, hj⟩ := fire
    have hjb := hj.2.1
    have split : j + (b - j) = b := by omega
    rw [← split]
    apply suffix_candidate j (b-j) D C _ (fun t => cand j (t ++ z))
      (hit j) (hfixed j hj.1 hjb)
    intro p t hp ht he
    obtain ⟨i, hi, alive⟩ := hcover (p ++ t) z (by simp [hp, ht, split]) hz he
    have eq := first_unique hi hj
    subst i
    have htake : (p ++ t).take j = p := by rw [← hp, List.take_left]
    have hdrop : (p ++ t).drop j = t := by rw [← hp, List.drop_left]
    rw [htake, hdrop] at alive
    exact alive
  · apply total_budget
    intro x hx
    have fail : ¬ E (x ++ z) := by
      intro he
      obtain ⟨i, hi, _⟩ := hcover x z hx hz he
      exact fire ⟨i, hi⟩
    simp [indicator, fail]

end TMSelector
