import TMAlias
import TMDiscard

/-!
# Prefix retention and suffix diffusion

The decision to retain a coin word observes only its first a.length bits.
The suffix uses the actual intermediate row. All bounds count unconditioned
words, with no independence assumption on the retained rows.
-/
namespace TMRetain

open TMGeometry TMSelector TMDiscard
open TMContraction (norm)

def keep (a : List Bool) (p : Point) (w : List Bool) : Prop :=
  usable (act a (w.take a.length) p)

private theorem total_add (n : Nat) (f g : List Bool → Nat) :
    total n (fun w => f w + g w) = total n f + total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [total, total, total,
      ih (fun w => f (w ++ [false])) (fun w => g (w ++ [false])),
      ih (fun w => f (w ++ [true])) (fun w => g (w ++ [true]))]
    exact Nat.add_add_add_comm _ _ _ _

/-- Exchange two whole binary sums, without changing the order of bits in
either word. -/
theorem total_exchange (n m : Nat) (f : List Bool → List Bool → Nat) :
    total n (fun v => total m (fun u => f u v)) =
    total m (fun u => total n (fun v => f u v)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun u v => f u (v ++ [false])), ih (fun u v => f u (v ++ [true]))]
    exact (total_add _ _ _).symm

theorem count_prefix_first (n m : Nat) (E : List Bool → Prop) :
    count (n+m) E = total n (fun u => count m (fun v => E (u ++ v))) := by
  unfold count
  rw [total_append]
  exact total_exchange m n (fun u v => indicator (E (u ++ v)))

theorem act_append (a b u v : List Bool) (p : Point) (hu : u.length = a.length) :
    act (a++b) (u++v) p = act b v (act a u p) := by
  unfold act
  rw [List.zip_append hu.symm, List.reverse_append, TMCompat.rows_append]

theorem keep_append (a u v : List Bool) (p : Point) (hu : u.length = a.length) :
    keep a p (u++v) ↔ usable (act a u p) := by
  unfold keep
  rw [← hu,List.take_left]

/-- The exception mass acquires exactly the number of unused suffixes. -/
theorem discard_count (a b : List Bool) (p : Point) :
    count (a.length+b.length) (fun w => ¬ keep a p w) =
      count a.length (fun u => ¬ usable (act a u p)) * 2^b.length := by
  have const (n c : Nat) : total n (fun _ => c) = c*2^n := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total, ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
  rw [count,total_append,← const]
  have inner (v : List Bool) :
      total a.length (fun u => indicator (¬ keep a p (u++v))) =
      count a.length (fun u => ¬ usable (act a u p)) := by
    apply Nat.le_antisymm
    · apply count_mono
      intro u hu
      exact (not_congr (keep_append a u v p hu)).mp
    · apply count_mono
      intro u hu
      exact (not_congr (keep_append a u v p hu)).mpr
  simp_rw [inner]

/-- Quantitative bound on the unnormalized number of rejected paths. -/
theorem discarded (a b : List Bool) (p : Point) (hp : p ≠ (0,0)) :
    4^(a.count true/2)*count (a.length+b.length) (fun w => ¬ keep a p w) ≤
      3^(a.count true/2)*norm p*2^(a.length+b.length) := by
  rw [discard_count, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (discard a p hp)

/-- Any bound on suffix atoms starting from usable rows extends to all
retained words. The price 3^a.length depends only on the discarded prefix. -/
theorem retained (a b : List Bool) (p : Point) (M B : Nat)
    (bound : ∀ v : Point, usable v → ∀ t : Point,
      M^2*count b.length (fun w => TMProject.congr M (act b w v) t) ≤
      16*B*(norm v)^2*2^b.length) (t : Point) :
    M^2*count (a.length+b.length) (fun w => keep a p w ∧
      TMProject.congr M (act (a++b) w p) t) ≤
      16*B*(3^a.length*norm p)^2*2^(a.length+b.length) := by
  rw [count_prefix_first, Nat.pow_add, Nat.mul_comm (2^a.length), ← Nat.mul_assoc]
  apply total_budget
  intro u hu
  by_cases good : usable (act a u p)
  · have hg : norm (act a u p) ≤ 3^a.length*norm p := by
      simpa only [act,List.length_reverse,List.length_zip,hu,Nat.min_self] using
        norm_growth (a.zip u).reverse p
    apply Nat.le_trans _ (Nat.le_trans (bound _ good t)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg 2))))
    apply Nat.mul_le_mul_left
    apply count_mono
    intro v _ h
    rw [← act_append a b u v p hu]
    exact h.2
  · apply Nat.le_trans _ (Nat.zero_le _)
    rw [← Nat.zero_mul (2^b.length)]
    apply total_budget
    intro v _
    have h : ¬ keep a p (u++v) := fun hk => good ((keep_append a u v p hu).mp hk)
    simp [indicator,h]

end TMRetain
