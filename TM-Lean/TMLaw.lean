import TMDouble
import TMSelector
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The concrete path-counting law for the mixed network (§4.3)

Each binary word is read chronologically. At time t the law counts all
length-T words, including the arbitrary T−t unused bits. Consequently its
common denominator is exactly 2^T at every time. The two outgoing branches
are counted separately, even if they arrive at the same vertex.

All path counts in the conclusions use TMSelector.count. No abstract
probability evolution or independent per-step assumption is supplied as a
hypothesis: the evolution equation follows from counting and the edge
permutation. Coverage by sufficiently many wide blocks is still required.
-/

noncomputable section
namespace TMLaw
open TMSelector TMDouble

variable {α β : Type*}

/-- Read bits in order, starting from the given time and state. -/
def walkFrom (step : ℕ → α → Bool → α) : ℕ → α → Word → α
  | _, x, [] => x
  | t, x, b :: w => walkFrom step (t+1) (step t x b) w

def walk (step : ℕ → α → Bool → α) (x : α) := walkFrom step 0 x

private theorem walkFrom_snoc (step : ℕ → α → Bool → α) (t : ℕ) (x : α)
    (w : Word) (b : Bool) :
    walkFrom step t x (w ++ [b]) = step (t + w.length) (walkFrom step t x w) b := by
  induction w generalizing x t with
  | nil => simp [walkFrom]
  | cons c w ih =>
    rw [List.cons_append, walkFrom, ih, walkFrom, List.length_cons]
    rw [show t + 1 + w.length = t + (w.length + 1) by omega]

theorem walk_snoc (step : ℕ → α → Bool → α) (x : α) (w : Word) (b : Bool) :
    walk step x (w ++ [b]) = step w.length (walk step x w) b := by
  simpa only [walk, Nat.zero_add] using walkFrom_snoc step 0 x w b

private theorem total_congr (n : ℕ) {f g : Word → ℕ}
    (h : ∀ w, w.length = n → f w = g w) : total n f = total n g :=
  Nat.le_antisymm (total_mono n f g (fun w hw => (h w hw).le))
    (total_mono n g f (fun w hw => (h w hw).ge))

private theorem total_const (n c : ℕ) : total n (fun _ => c) = 2^n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.pow_succ', Nat.mul_assoc, Nat.two_mul]

private theorem total_mul (n : ℕ) (f : Word → ℕ) (c : ℕ) :
    total n f * c = total n (fun w => f w * c) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [total, Nat.add_mul, ih, ih, total]

private theorem total_sum [Fintype β] (n : ℕ) (f : β → Word → ℕ) :
    (∑ y, total n (f y)) = total n (fun w => ∑ y, f y w) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [total, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (ih (fun y w => f y (w ++ [false])))
      (ih (fun y w => f y (w ++ [true])))

def hits (step : ℕ → α → Bool → α) (x : α) (t : ℕ) (y : α) : ℕ :=
  count t (fun w => walk step x w = y)

/-- Count full-length words, including the bits after the observation time. -/
def prefixHits (step : ℕ → α → Bool → α) (x : α) (T t : ℕ) (y : α) : ℕ :=
  count T (fun w => walk step x (w.take t) = y)

theorem prefixHits_eq (step : ℕ → α → Bool → α) (x : α) {T t : ℕ}
    (y : α) (ht : t ≤ T) : prefixHits step x T t y = 2^(T-t) * hits step x t y := by
  unfold prefixHits hits count
  rw [← total_const (T-t)]
  conv => lhs; arg 1; rw [← Nat.add_sub_of_le ht]
  rw [total_append]
  apply total_congr
  intro v _
  apply total_congr
  intro w hw
  dsimp only
  rw [show (w ++ v).take t = w by rw [← hw, List.take_left]]

theorem sum_hits [Fintype α] (step : ℕ → α → Bool → α) (x : α) (t : ℕ) (f : α → ℕ) :
    (∑ y, hits step x t y * f y) = total t (fun w => f (walk step x w)) := by
  classical
  unfold hits count
  simp_rw [total_mul]
  rw [total_sum t (fun y w => indicator (walk step x w = y) * f y)]
  apply total_congr
  intro w _
  rw [Finset.sum_eq_single (walk step x w)]
  · simp [indicator_of_true]
  · intro z _ hz
    rw [indicator_of_false (Ne.symm hz), Nat.zero_mul]
  · simp

theorem hits_mass [Fintype α] (step : ℕ → α → Bool → α) (x : α) (t : ℕ) :
    (∑ y, hits step x t y) = 2^t := by
  simpa only [total_const, Nat.mul_one] using sum_hits step x t (fun _ => 1)

def forward (P : ℕ → Equiv.Perm (α × Bool)) (t : ℕ) (x : α) (b : Bool) :=
  (P t (x,b)).1

variable [Fintype α] (P : ℕ → Equiv.Perm (α × Bool))

/-- Counting the final branch by its output endpoint. -/
theorem hits_evolve (x : α) (t : ℕ) (y : α) :
    hits (forward P) x (t+1) y =
      hits (forward P) x t (incoming P t y false) +
      hits (forward P) x t (incoming P t y true) := by
  classical
  let H := hits (forward P) x t
  have outgoing (b : Bool) :
      total t (fun w => indicator (walk (forward P) x (w ++ [b]) = y)) =
        ∑ z, H z * indicator (forward P t z b = y) := by
    unfold H
    rw [sum_hits]
    apply total_congr
    intro w hw
    rw [walk_snoc, hw]
  have he := edge_sum P t (fun z y' => H z * indicator (y' = y))
  simp only [Fintype.sum_bool, Finset.sum_add_distrib] at he
  have one (c : Bool) : (∑ z, H (incoming P t z c) * indicator (z = y)) =
      H (incoming P t y c) := by
    rw [Finset.sum_eq_single y]
    · simp [indicator_of_true]
    · intro z _ hz
      rw [indicator_of_false hz, Nat.mul_zero]
    · simp
  rw [one, one] at he
  rw [hits, count, total, outgoing, outgoing, Nat.add_comm]
  exact he.trans (Nat.add_comm _ _)


/-- The law of complete binary words at every observation time. -/
def pathLaw (x : α) (T : ℕ) : TMMixing.Law (network P) T (2^T) where
  p := prefixHits (forward P) x T
  mass := by
    intro t ht
    change TMMixing.total Finset.univ.toList (prefixHits (forward P) x T t) = 2^T
    rw [TMMixing.total, Finset.sum_map_toList]
    simp_rw [prefixHits_eq (forward P) x _ ht]
    rw [← Finset.mul_sum, hits_mass, ← Nat.pow_add, Nat.sub_add_cancel ht]
  evolve := by
    intro t ht y
    rw [prefixHits_eq _ _ _ ht, prefixHits_eq _ _ _ (Nat.le_of_lt ht),
        prefixHits_eq _ _ _ (Nat.le_of_lt ht), hits_evolve,
        ← Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ',
        show (T-t.succ).succ = T-t by omega]
    rfl

/-- General finite-state bound for literal binary path counts. -/
theorem path_bound (x : α) {s T : ℕ}
    (blocks : TMMixing.Blocks (network P) s
      ((2^(Fintype.card α) * Fintype.card α) * Fintype.card α) T)
    (y : α) :
    Fintype.card α * count T (fun w => walk (forward P) x w = y) ≤ 8 * 2^T := by
  have h := TMMixing.mixing (s := s) (pathLaw P x T) (Nat.le_refl T)
  rw [show TMMixing.size (network P) = Fintype.card α by
    simp [TMMixing.size, network]] at h
  have q := h blocks y
  change Fintype.card α * prefixHits (forward P) x T T y ≤ _ at q
  simpa only [prefixHits_eq _ _ _ (Nat.le_refl T), Nat.sub_self, Nat.pow_zero,
    Nat.one_mul, hits] using q

variable {m : ℕ} [NeZero m] [Fintype β]

/-- Concrete mixed-parity row and arbitrary permuted second factor. -/
def mixedLaw (sign : ℕ → Bool) (p : ℕ → Bool → Equiv.Perm β)
    (x : Row m × β) (T : ℕ) :
    TMMixing.Law (mixedNetwork m sign p) T (2^T) :=
  pathLaw (fun t => joined (rowEdge m (sign t)) (p t)) x T

theorem mixedLaw_apply (sign : ℕ → Bool) (p : ℕ → Bool → Equiv.Perm β)
    (x : Row m × β) (T t : ℕ) (y : Row m × β) :
    (mixedLaw sign p x T).p t y =
      count T (fun w => walk (advance sign p) x (w.take t) = y) := rfl

/-- Probability cap for the two explicit signed updates, with no
probability-law hypothesis and with every full word counted once. -/
theorem mixed_path_bound (sign : ℕ → Bool) (p : ℕ → Bool → Equiv.Perm β)
    (x : Row m × β) {s T : ℕ}
    (blocks : TMMixing.Blocks (mixedNetwork m sign p) s
      ((2^(2*m*m * Fintype.card β) * (2*m*m * Fintype.card β)) *
        (2*m*m * Fintype.card β)) T)
    (y : Row m × β) :
    (2*m*m * Fintype.card β) * count T (fun w => walk (advance sign p) x w = y) ≤
      8 * 2^T := by
  have h := mixed_mixing sign p (mixedLaw sign p x T) (Nat.le_refl T) blocks y
  change (2*m*m * Fintype.card β) * prefixHits (advance sign p) x T T y ≤ _ at h
  simpa only [prefixHits_eq _ _ _ (Nat.le_refl T), Nat.sub_self, Nat.pow_zero,
    Nat.one_mul, hits] using h

/-- The same estimate when the even modulus is absent. -/
theorem odd_path_bound (p : ℕ → Bool → Equiv.Perm β) (x : β) {s T : ℕ}
    (blocks : TMMixing.Blocks (oddNetwork p) s
      ((2^(Fintype.card β) * Fintype.card β) * Fintype.card β) T)
    (y : β) :
    Fintype.card β * count T (fun w => walk (fun t z b => p t b z) x w = y) ≤
      8 * 2^T :=
  path_bound (fun t => oddEdge (p t)) x blocks y

/-- Exact link between the graph hypothesis and chronological path words.
An arbitrary starting time is allowed because the signs need not be periodic. -/
theorem route_iff_word {s t : ℕ} {x y : α} :
    TMMixing.Route (network P) s x t y ↔
      ∃ w : Word, s + w.length = t ∧ walkFrom (forward P) s x w = y := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[], rfl, rfl⟩
    | @next j z c h ih =>
      obtain ⟨w, hw, hx⟩ := ih
      change walkFrom (forward P) s x w = incoming P j z c at hx
      obtain ⟨b,hb⟩ := (incoming_iff P j _ z).mp ⟨c, hx.symm⟩
      refine ⟨w ++ [b], by simp [hw, ← Nat.add_assoc], ?_⟩
      rw [walkFrom_snoc, hw]
      exact hb
  · rintro ⟨w, rfl, rfl⟩
    induction w using List.reverseRecOn with
    | nil => exact TMMixing.Route.start
    | append_singleton w b ih =>
      rw [walkFrom_snoc, List.length_append, List.length_singleton, ← Nat.add_assoc]
      exact route_step P ih b

/-- The route criterion with both explicit mixed-coordinate updates. -/
theorem mixed_route_iff_word (sign : ℕ → Bool) (p : ℕ → Bool → Equiv.Perm β)
    {s t : ℕ} {x y : Row m × β} :
    TMMixing.Route (mixedNetwork m sign p) s x t y ↔
      ∃ w : Word, s + w.length = t ∧ walkFrom (advance sign p) s x w = y :=
  route_iff_word (fun j => joined (rowEdge m (sign j)) (p j))

end TMLaw
