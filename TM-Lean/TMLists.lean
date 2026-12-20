import Std

/-!
# Adaptive prediction from the right (§2)

An alphabet is enumerated by a list `alphabet` of length B. The prediction
rule `p tail x` says whether the already decoded suffix `tail` predicts `x`.
No independence or bound on the amount of suffix used is assumed. Any
additional fixed end context can be included in the rule itself.

`adaptive_weighted_sum` is an integer estimate for arbitrary hit weight X
and miss weight Y ≤ X. `adaptive_count` specializes to X = B, Y = L, where
at most L symbols are predicted at each step. A final lemma sums the
count bound over all choices of an extra end context.
-/

namespace TMLists

universe u v
variable {α : Type u} {β : Type v}

/-- Enumerate length-k words by choosing the suffix before the head. -/
def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => (words alphabet k).flatMap fun tail =>
      alphabet.map fun x => x :: tail

theorem mem_words (alphabet : List α) (k : Nat) (w : List α) :
    w ∈ words alphabet k ↔ w.length = k ∧ ∀ x ∈ w, x ∈ alphabet := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons x tail =>
      simp only [words, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨t, ht, y, hy, rfl, rfl⟩
        exact ⟨((ih t).mp ht).1, hy, ((ih t).mp ht).2⟩
      · rintro ⟨len, hx, htail⟩
        exact ⟨tail, (ih tail).mpr ⟨len, htail⟩, x, hx, rfl, rfl⟩

theorem nodup_words {alphabet : List α} (ha : alphabet.Nodup) (k : Nat) :
    (words alphabet k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro tail _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).1) ha
    · apply List.Pairwise.imp _ ih
      intro t s hts w hw z hz
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
      exact fun eq => hts (List.cons.inj eq).2

abbrev Rule (α : Type u) := List α → α → Bool

def misses (p : Rule α) : List α → Nat
  | [] => 0
  | x :: t => if p t x then misses p t else misses p t + 1

def weight (p : Rule α) (X Y : Nat) : List α → Nat
  | [] => 1
  | x :: t => (if p t x then X else Y) * weight p X Y t

private theorem one_step (a : List α) (p : α → Bool) (X Y W : Nat) (hy : Y ≤ X) :
    (a.map fun x => (if p x then X else Y) * W).sum =
      (a.length * Y + a.countP p * (X-Y)) * W := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, List.countP_cons,
        Nat.succ_mul, ← Nat.add_mul]
    apply congrArg (· * W)
    cases p x <;> simp [Nat.add_mul] <;> omega

private theorem step_bound (a : List α) (p : Rule α) {L X Y : Nat}
    (hp : ∀ t, a.countP (p t) ≤ L) (hy : Y ≤ X) (tails : List (List α)) :
    ((tails.flatMap fun t => a.map fun x => x :: t).map (weight p X Y)).sum ≤
      (a.length * Y + L * (X-Y)) * (tails.map (weight p X Y)).sum := by
  induction tails with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, Nat.mul_add]
    apply Nat.add_le_add _ ih
    rw [List.map_map]
    change (a.map fun x => (if p t x then X else Y) * weight p X Y t).sum ≤ _
    rw [one_step a (p t) X Y _ hy]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hp t)) _)

/-- Sharp one-step bound iterated for an arbitrary number of adaptive steps. -/
theorem adaptive_weighted_sum (a : List α) (p : Rule α) {L X Y : Nat}
    (hp : ∀ t, a.countP (p t) ≤ L) (hy : Y ≤ X) (k : Nat) :
    ((words a k).map (weight p X Y)).sum ≤ (a.length * Y + L * (X-Y)) ^ k := by
  induction k with
  | zero => simp [words, weight]
  | succ k ih =>
    rw [words, Nat.pow_succ']
    exact Nat.le_trans (step_bound a p hp hy _) (Nat.mul_le_mul_left _ ih)

private theorem few_misses (p : Rule α) {X Y : Nat} (hy : Y ≤ X) (w : List α)
    (m : Nat) (hm : misses p w ≤ m) :
    X ^ w.length * Y ^ m ≤ weight p X Y w * X ^ m := by
  induction w generalizing m with
  | nil => simpa [weight] using Nat.pow_le_pow_left hy m
  | cons x t ih =>
    rw [misses] at hm
    rw [weight, List.length_cons, Nat.pow_succ']
    cases h : p t x with
    | true =>
      simp only [h, ite_true] at hm ⊢
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (ih m hm)
    | false =>
      simp only [h, Bool.false_eq_true, ite_false] at hm ⊢
      cases m with
      | zero => omega
      | succ m =>
        rw [Nat.pow_succ Y, Nat.pow_succ X m]
        have H := Nat.mul_le_mul_left (X * Y) (ih m (by omega))
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans H (Nat.le_of_eq (by ac_rfl)))


private theorem count_lower_bound (p : Rule α) {X Y : Nat} (hy : Y ≤ X)
    (k m : Nat) (ws : List (List α)) (hk : ∀ w ∈ ws, w.length = k) :
    ws.countP (fun w => decide (misses p w ≤ m)) * (X^k * Y^m) ≤
      (ws.map (weight p X Y)).sum * X^m := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have ht := ih (fun t h => hk t (List.mem_cons_of_mem _ h))
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_mul,
      Nat.add_comm (_ * (X^k * Y^m))]
    apply Nat.add_le_add _ ht
    by_cases h : misses p w ≤ m
    · simp only [h, decide_true, ite_true, Nat.one_mul]
      have hw := few_misses p hy w m h
      rw [hk w List.mem_cons_self] at hw
      exact hw
    · simp [h]

/-- Number of words with at most m prediction failures, for a fixed end context. -/
def count (alphabet : List α) (p : Rule α) (k m : Nat) :=
  (words alphabet k).countP fun w => decide (misses p w ≤ m)

/-- Cleared-denominator form of the list estimate:
    count · L^m ≤ (2L)^k · B^m where B = a.length. -/
theorem adaptive_count (a : List α) (p : Rule α) {L : Nat}
    (ha : 0 < a.length) (hL : L ≤ a.length) (hp : ∀ t, a.countP (p t) ≤ L)
    (k m : Nat) :
    count a p k m * L^m ≤ (2 * L)^k * a.length^m := by
  have hlo := count_lower_bound p hL k m (words a k)
    (fun w hw => ((mem_words a k w).mp hw).1)
  have hup := adaptive_weighted_sum a p hp hL k
  have hbase : a.length * L + L * (a.length - L) ≤ (2 * L) * a.length := by
    rw [Nat.mul_comm a.length L, Nat.mul_assoc, Nat.two_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left L (Nat.sub_le _ _)) _
  have h := Nat.le_trans hlo
    (Nat.mul_le_mul_right _ (Nat.le_trans hup (Nat.pow_le_pow_left hbase k)))
  rw [Nat.mul_pow] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) ha)
  unfold count
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

/-- Sum over an arbitrary finite collection of additional suffix contexts.
    The rule can depend on both the context and the complete suffix. -/
theorem adaptive_count_contexts (a : List α) (p : β → Rule α) {L : Nat}
    (ha : 0 < a.length) (hL : L ≤ a.length)
    (hp : ∀ c t, a.countP (p c t) ≤ L)
    (contexts : List β) (k m : Nat) :
    (contexts.map fun c => count a (p c) k m).sum * L^m ≤
      contexts.length * ((2 * L)^k * a.length^m) := by
  induction contexts with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_mul, Nat.add_comm]
    exact Nat.add_le_add ih (adaptive_count a (p c) ha hL (hp c) k m)

end TMLists
