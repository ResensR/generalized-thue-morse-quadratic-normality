import Std

/-!
# Finite mixing from repeated reachability (§4.2)

Time-dependent binary doubly stochastic transitions are specified by the two
predecessors of each output, allowing repetitions. All masses use a common
integer denominator D over a finite horizon. For an ordinary binary walk
starting at one point one may take D = 2^horizon.

We use a direct alternative to the variance argument. Mark inputs heavier
than 4/N, and keep a mark only if *both* predecessors are marked. Marks
cannot increase in number. A block in which each state reaches N/4 states
must strictly decrease a nonzero population of fewer than N/4 marks.
An unmarked state's deficit from a common upper bound loses at most a
factor two each time this population shrinks, even on arbitrarily long
blocks. Thus N blocks improve any sufficiently high initial upper bound
by a fixed amount.
-/

namespace TMMixing

universe u
variable {α : Type u}

def total (states : List α) (f : α → Nat) := (states.map f).sum

private theorem total_le {f g : α → Nat} (h : ∀ x, f x ≤ g x) (l : List α) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a) ih

private theorem total_eq_pointwise {f g : α → Nat} (h : ∀ x, f x ≤ g x)
    {l : List α} (eq : total l f = total l g) {x : α} (hx : x ∈ l) :
    f x = g x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    change f a + total l f = g a + total l g at eq
    have h1 := h a
    have h2 := total_le h l
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · exact ih (by omega) ht

private theorem total_scale (l : List α) (c : Nat) (f : α → Nat) :
    total l (fun x => c * f x) = c * total l f := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change c * f a + total l (fun x => c * f x) = c * (f a + total l f)
    rw [ih, Nat.mul_add]

private theorem along {P : Nat → Prop} {i j : Nat} (h : i ≤ j) (start : P i)
    (step : ∀ t, i ≤ t → t < j → P t → P (t+1)) : P j := by
  induction h with
  | refl => exact start
  | @step t h ih =>
    exact step t h (Nat.lt_succ_self _) (ih (fun a b c => step a b (by omega)))

/-- Incoming edges have weight 1/2 apiece. Balance counts outgoing edges
with multiplicity by summing arbitrary natural-valued functions. -/
structure Network (α : Type u) where
  states : List α
  nodup : states.Nodup
  all : ∀ x, x ∈ states
  pred : Nat → α → Bool → α
  balance : ∀ t (f : α → Nat),
    total states (fun y => f (pred t y false) + f (pred t y true)) =
      2 * total states f

variable (S : Network α)

abbrev size := S.states.length

def bit (b : Bool) : Nat := if b then 1 else 0

def card (b : α → Bool) := total S.states (fun x => bit (b x))

private theorem card_le (b : α → Bool) : card S b ≤ size S := by
  have hl (l : List α) : total l (fun x => bit (b x)) ≤ l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      change bit (b a) + total l (fun x => bit (b x)) ≤ l.length + 1
      simp only [bit] at *
      split <;> omega
  exact hl _

private theorem unmarked {b : α → Bool} (h : card S b = 0) (x : α) : b x = false := by
  have hzero : total S.states (fun _ => 0) = 0 := by
    simp [total, List.map_const']
  have eq := total_eq_pointwise
    (f := fun _ => 0) (g := fun y => bit (b y)) (fun _ => Nat.zero_le _)
    (hzero.trans h.symm) (S.all x)
  cases hbx : b x <;> simp [hbx, bit] at eq ⊢

private theorem mark_exists {b : α → Bool} (h : 0 < card S b) : ∃ x, b x = true := by
  apply Classical.byContradiction
  intro hn
  have hx (x : α) : b x = false := by
    cases e : b x with
    | false => rfl
    | true => exact False.elim (hn ⟨x, e⟩)
  simp [card, total, hx, bit, List.map_const'] at h

/-- A route follows an incoming edge of positive weight at each time. -/
inductive Route (i : Nat) (x : α) : Nat → α → Prop
  | start : Route i x i x
  | next {t : Nat} {y : α} (b : Bool) :
      Route i x t (S.pred t y b) → Route i x (t+1) y

/-- Every input reaches at least a quarter of the states.
Formulated as a lower bound on any set covering these outputs. -/
def Wide (i j : Nat) : Prop :=
  i ≤ j ∧ ∀ x (b : α → Bool), (∀ y, Route S i x j y → b y = true) →
    size S ≤ 4 * card S b

/-- Mark propagation starting at time s. -/
def marks (s : Nat) (b : α → Bool) : Nat → α → Bool
  | 0 => b
  | t+1 => if t < s then b else fun y =>
      marks s b t (S.pred t y false) && marks s b t (S.pred t y true)

variable {S} {s : Nat} {b : α → Bool}

@[simp] theorem marks_start (S : Network α) (s : Nat) (b : α → Bool) :
    marks S s b s = b := by
  cases s <;> simp [marks]

private theorem mark_step {t : Nat} (st : s ≤ t) (y : α) :
    marks S s b (t+1) y =
      (marks S s b t (S.pred t y false) && marks S s b t (S.pred t y true)) := by
  rw [marks, ite_eq_right (by omega)]

private theorem count_step {t : Nat} (st : s ≤ t) :
    card S (marks S s b (t+1)) ≤ card S (marks S s b t) ∧
    (card S (marks S s b (t+1)) = card S (marks S s b t) →
      ∀ y v, marks S s b t (S.pred t y v) = marks S s b (t+1) y) := by
  let m := marks S s b
  let f := fun y => 2 * bit (m (t+1) y)
  let g := fun y => bit (m t (S.pred t y false)) + bit (m t (S.pred t y true))
  have h (y : α) : f y ≤ g y := by
    simp only [f, g, m, mark_step st]
    cases marks S s b t (S.pred t y false) <;>
      cases marks S s b t (S.pred t y true) <;> decide
  have hf : total S.states f = 2 * card S (m (t+1)) := total_scale _ _ _
  have hg : total S.states g = 2 * card S (m t) :=
    S.balance t (fun x => bit (m t x))
  constructor
  · have hle := total_le h S.states
    rw [hf, hg] at hle
    exact Nat.le_of_mul_le_mul_left hle (by decide)
  · intro heq y v
    have eq := total_eq_pointwise h
      (hf.trans ((congrArg (2 * ·) heq).trans hg.symm)) (S.all y)
    simp only [f, g, m, mark_step st] at eq
    rw [mark_step st]
    cases v <;> cases h0 : marks S s b t (S.pred t y false) <;>
      cases h1 : marks S s b t (S.pred t y true) <;> simp [bit, h0, h1] at eq ⊢

private theorem count_mono {i j : Nat} (si : s ≤ i) (ij : i ≤ j) :
    card S (marks S s b j) ≤ card S (marks S s b i) := by
  exact along (P := fun t => card S (marks S s b t) ≤ card S (marks S s b i))
    ij (Nat.le_refl _) (fun _ it _ h =>
      Nat.le_trans (count_step (Nat.le_trans si it)).1 h)

private theorem route_persists {i j : Nat} {x y : α} (r : Route S i x j y)
    (si : s ≤ i) (mark : marks S s b i x = true)
    (eq : card S (marks S s b j) = card S (marks S s b i)) :
    marks S s b j y = true := by
  induction r with
  | start => exact mark
  | @next t y branch r ih =>
    have it : i ≤ t := by
      clear ih eq
      generalize S.pred t y branch = z at r
      induction r with
      | start => exact Nat.le_refl _
      | next _ _ h => omega
    have st := Nat.le_trans si it
    have h₁ := count_mono (S := S) (b := b) si it
    have h₂ := count_step (S := S) (b := b) st
    have eq' := Nat.le_antisymm h₁ (eq ▸ h₂.1)
    rw [← h₂.2 (eq.trans eq'.symm) y branch]
    exact ih eq'

private theorem wide_drop {i j : Nat} (si : s ≤ i) (wide : Wide S i j)
    (few : 4 * card S (marks S s b i) < size S)
    (pos : 0 < card S (marks S s b i)) :
    card S (marks S s b j) < card S (marks S s b i) := by
  have hle := count_mono (S := S) (b := b) si wide.1
  apply Nat.lt_of_le_of_ne hle
  intro eq
  obtain ⟨x, hx⟩ := mark_exists S pos
  have bad := wide.2 x (marks S s b j)
    (fun _ r => route_persists r si hx eq)
  omega

/-- The interval contains n successive wide blocks, of arbitrary lengths. -/
inductive Blocks (S : Network α) (s : Nat) : Nat → Nat → Prop
  | start : Blocks S s 0 s
  | next {n i j} : Blocks S s n i → Wide S i j → Blocks S s (n+1) j

theorem Blocks.ordered {n j} (h : Blocks S s n j) : s ≤ j := by
  induction h with
  | start => exact Nat.le_refl _
  | next _ w ih => exact Nat.le_trans ih w.1

/-- A small initial marked set disappears within N wide blocks. -/
theorem clearing {j : Nat} (h : Blocks S s (size S) j)
    (few : 4 * card S b < size S) (y : α) :
    marks S s b j y = false := by
  have decay {n i : Nat} (hs : Blocks S s n i) :
      card S (marks S s b i) ≤ card S b - n := by
    induction hs with
    | start => simp
    | @next n i j h w ih =>
      have hle := count_mono (S := S) (b := b) h.ordered w.1
      by_cases hp : 0 < card S (marks S s b i)
      · have drop := wide_drop h.ordered w (by omega) hp
        omega
      · omega
  have hh := decay h
  exact unmarked S (by omega : card S (marks S s b j) = 0) y

/-- All rows are given with the same denominator D, cleared in the equations. -/
structure Law (S : Network α) (T D : Nat) where
  p : Nat → α → Nat
  mass : ∀ t, t ≤ T → total S.states (p t) = D
  evolve : ∀ t, t < T → ∀ y, 2 * p (t+1) y =
    p t (S.pred t y false) + p t (S.pred t y true)

variable {T D : Nat} (P : Law S T D)

def heavy (s : Nat) (x : α) : Bool := decide (4 * D < size S * P.p s x)

private theorem few_heavy (hs : s ≤ T) (hn : 0 < size S) :
    4 * card S (heavy P s) < size S := by
  have pt (x : α) :
      (4*D+1) * bit (heavy P s x) ≤ size S * P.p s x := by
    by_cases h : 4*D < size S * P.p s x
    · simp [bit, heavy, h]
      omega
    · simp [bit, heavy, h]
  have bound := total_le pt S.states
  rw [total_scale, total_scale, P.mass s hs] at bound
  change (4*D+1) * card S (heavy P s) ≤ size S * D at bound
  rw [Nat.succ_mul, Nat.mul_right_comm] at bound
  apply Nat.lt_of_not_ge
  intro h
  have := Nat.mul_le_mul_right D h
  omega

private theorem value_le (hs : s ≤ T) (x : α) : P.p s x ≤ D := by
  have aux (l : List α) (hx : x ∈ l) : P.p s x ≤ total l (P.p s) := by
    induction l with
    | nil => simp at hx
    | cons a l ih =>
      change P.p s x ≤ P.p s a + total l (P.p s)
      rcases List.mem_cons.mp hx with rfl | ht
      · omega
      · have := ih ht
        omega
  exact Nat.le_trans (aux _ (S.all x)) (Nat.le_of_eq (P.mass s hs))

private def bonus (D k : Nat) (b : Bool) : Nat := if b then 0 else 2^k * D

private theorem bonus_step {t : Nat} (st : s ≤ t) (y : α) :
    2 * bonus D (card S (marks S s b (t+1))) (marks S s b (t+1) y) ≤
      bonus D (card S (marks S s b t)) (marks S s b t (S.pred t y false)) +
      bonus D (card S (marks S s b t)) (marks S s b t (S.pred t y true)) := by
  obtain ⟨le, unchanged⟩ := count_step (S := S) (b := b) st
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · rw [eq, unchanged eq y false, unchanged eq y true, Nat.two_mul]
    exact Nat.le_refl _
  · have drop := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (n := 2) (by decide) lt)
    rw [Nat.pow_succ', Nat.mul_assoc] at drop
    generalize card S (marks S s b (t+1)) = A at drop ⊢
    generalize card S (marks S s b t) = B at drop ⊢
    rw [mark_step st]
    cases marks S s b t (S.pred t y false) <;>
      cases marks S s b t (S.pred t y true) <;> simp [bonus] <;> omega

private def load (t : Nat) (x : α) := 2^(size S) * (size S * P.p t x)

private theorem load_step {t : Nat} (ht : t < T) (y : α) :
    2 * load P (t+1) y =
      load P t (S.pred t y false) + load P t (S.pred t y true) := by
  unfold load
  rw [← Nat.mul_add, ← Nat.mul_add, ← P.evolve t ht y]
  ac_rfl

private theorem improve {j C : Nat} (h : Blocks S s (size S) j)
    (hj : j ≤ T) (hn : 0 < size S)
    (upper : ∀ x, load P s x ≤ C)
    (high : ∃ x, 8 * D < size S * P.p s x) :
    ∀ y, load P j y + D ≤ C := by
  let f := marks S s (heavy P s)
  have base (x : α) : load P s x + bonus D (card S (f s)) (f s x) ≤ C := by
    simp only [f, marks_start]
    by_cases hx : 4 * D < size S * P.p s x
    · simpa [bonus, heavy, hx] using upper x
    · have eq : heavy P s x = false := by simp [heavy, hx]
      rw [eq]
      change load P s x + 2 ^ card S (heavy P s) * D ≤ C
      have le := Nat.mul_le_mul_right D
        (Nat.pow_le_pow_right (n := 2) (by decide) (card_le S (heavy P s)))
      apply Nat.le_trans (Nat.add_le_add_left le (load P s x))
      obtain ⟨z,hz⟩ := high
      apply Nat.le_trans _ (upper z)
      unfold load
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
  have prop := along
    (P := fun i => ∀ x, load P i x + bonus D (card S (f i)) (f i x) ≤ C)
    h.ordered base (by
      intro t st tj ih y
      have left := ih (S.pred t y false)
      have right := ih (S.pred t y true)
      have av := load_step P (Nat.lt_of_lt_of_le tj hj) y
      have cost := bonus_step (S := S) (D := D) (b := heavy P s) st y
      unfold f at *
      omega)
  intro y
  have q := prop y
  unfold f at q
  rw [clearing h (few_heavy P (Nat.le_trans h.ordered hj) hn) y] at q
  have hp := Nat.mul_le_mul_right D
    (Nat.pow_pos (a := 2) (n := card S (marks S s (heavy P s) j)) (by decide))
  simp only [bonus, Bool.false_eq_true, ite_false] at q
  omega

/-- The pointwise cap persists through any further steps, wide or otherwise. -/
theorem cap_persists {j : Nat} (sj : s ≤ j) (hj : j ≤ T)
    (h : ∀ x, size S * P.p s x ≤ 8 * D) :
    ∀ x, size S * P.p j x ≤ 8 * D := by
  apply along (P := fun i => ∀ x, size S * P.p i x ≤ 8*D) sj h
  intro t _ tj ih x
  have h₁ := ih (S.pred t x false)
  have h₂ := ih (S.pred t x true)
  have twice := congrArg (fun n => size S * n) (P.evolve t (Nat.lt_of_lt_of_le tj hj) x)
  rw [Nat.mul_left_comm, Nat.mul_add] at twice
  omega

private theorem split_blocks (a n : Nat) {j : Nat} (blocks : Blocks S s (a+n) j) :
    ∃ i, Blocks S s a i ∧ Blocks S i n j := by
  induction n generalizing j with
  | zero => exact ⟨j, blocks, Blocks.start⟩
  | succ n ih =>
    rw [Nat.add_succ] at blocks
    cases blocks with
    | next h w =>
      obtain ⟨i, first, last⟩ := ih h
      exact ⟨i, first, last.next w⟩

/-- After k groups of N wide blocks, either the cap holds or every
scaled load has dropped by at least k denominator units. -/
private theorem group_bound (hn : 0 < size S) (k : Nat) {j : Nat}
    (hj : j ≤ T) (h : Blocks S s (k * size S) j) :
    (∀ x, size S * P.p j x ≤ 8 * D) ∨
    (∀ x, load P j x + k * D ≤ 2^(size S) * (size S * D)) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_mul] at h
    cases h
    right
    intro x
    rw [Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (value_le P hj x))
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨i, hi, block⟩ := split_blocks _ _ h
    by_cases high : ∃ x, 8 * D < size S * P.p i x
    · rcases ih (Nat.le_trans block.ordered hj) hi with safe | upper
      · exact Or.inl (cap_persists P block.ordered hj safe)
      · let C := 2^(size S) * (size S * D)
        have top (x : α) : load P i x ≤ C - k*D := by
          have := upper x
          unfold C
          omega
        right
        intro x
        have drop := improve P block hj hn top high x
        have prev := upper x
        rw [Nat.succ_mul]
        unfold C at drop
        omega
    · left
      exact cap_persists P block.ordered hj
        (fun x => Nat.le_of_not_lt fun hx => high ⟨x,hx⟩)

/-- Main mixing estimate. N²·2^N wide blocks suffice, with no upper
bound on any block's duration. The conclusion is N·p(x) ≤ 8D for
integer masses of total D, i.e. probability at most 8/N. -/
theorem mixing {j : Nat} (hj : j ≤ T)
    (blocks : Blocks S s ((2^(size S) * size S) * size S) j) :
    ∀ x, size S * P.p j x ≤ 8 * D := by
  intro x
  have hn : 0 < size S := List.length_pos_of_mem (S.all x)
  rcases group_bound P hn _ hj blocks with safe | low
  · exact safe x
  · have hx := low x
    rw [Nat.mul_assoc] at hx
    have hl : load P j x ≤ 0 := by omega
    unfold load at hl
    apply Nat.le_of_mul_le_mul_left (c := 2^(size S)) _ (Nat.pow_pos (by decide))
    exact Nat.le_trans hl (Nat.zero_le _)

end TMMixing
