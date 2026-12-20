import TMMarkov
import TMLevels

/-!
# Uniform control of all inverse prefix norms in §5.2

The threshold exponent is r = floor((t-16V)₊ / 16), with t the number of
negative signs in the prefix. Dividing the adjugate norm by 2^j gives
the inverse norm at length j. We prove a simultaneous estimate by finite
binary counting. Only the first prefix for each exponent incurs a cost,
no matter how far apart the negative signs lie.
-/

namespace TMPrefix
open TMSelector TMBudget TMLevels TMMarkov
open TMError (adj)

def Bad (s : Word) (V : Nat) (w : Word) : Prop :=
  ∃ j, j ≤ s.length ∧
    2^j < 2^(rise (16*V) (level s j)) * adj ((s.zip w).take j)

def Fails (s : Word) (j r : Nat) (w : Word) : Prop :=
  2^j < 2^r * adj ((s.zip w).take j)

/-- Right multiplication cannot increase the normalized adjugate norm. -/
theorem propagate (u : TMGeometry.Word) (r : Nat) {i j : Nat} (hij : i ≤ j)
    (h : 2^r * adj (u.take i) ≤ 2^i) : 2^r * adj (u.take j) ≤ 2^j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    exact he ▸ h
  | succ j ih =>
    by_cases eq : i = j+1
    · exact eq ▸ h
    have hp := ih (by omega)
    have step : adj (u.take (j+1)) ≤ 2 * adj (u.take j) := by
      rw [List.take_add_one]
      cases u[j]? with
      | none => simp; omega
      | some a =>
        obtain ⟨s,b⟩ := a
        exact adj_snoc _ _ _
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (2^j)]
    exact Nat.mul_le_mul_left _ hp

theorem earlier {s w : Word} {i j r : Nat} (hij : i ≤ j)
    (hj : Fails s j r w) : Fails s i r w := by
  unfold Fails at *
  exact Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (propagate (s.zip w) r hij h) hj)

theorem zero_impossible (s w : Word) (j : Nat) : ¬ Fails s j 0 w := by
  intro h
  have h0 := earlier (Nat.zero_le j) h
  exact Nat.not_lt_of_ge (Nat.le_refl 1) h0

/-- The available factor (4/3)^k pays for 2^r from Markov and 2^(V+r)
from the dyadic summation. The only numerical calculation is 4·3^8 ≤ 4^8. -/
theorem power_budget (V r k : Nat) (hk : 8*(V+r) ≤ k) :
    (2^(V+r) * 2^r) * 3^k ≤ 4^k := by
  have hsmall : 2^(V+r)*2^r ≤ 4^(V+r) := by
    change _ ≤ (2*2)^(V+r)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h := Nat.pow_le_pow_left (by decide : 4*3^8 ≤ 4^8) (V+r)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  calc
    _ ≤ 4^(V+r) * 3^k := Nat.mul_le_mul_right _ hsmall
    _ = (4^(V+r)*3^(8*(V+r)))*3^(k-8*(V+r)) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk]
    _ ≤ 4^(8*(V+r))*4^(k-8*(V+r)) :=
      Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)
    _ = 4^k := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]

theorem short_bound (s : Word) (V r : Nat)
    (hk : 8*(V+r) ≤ s.count true / 2) :
    2^(V+r) * count s.length (fun w => 2^s.length < 2^r * adj (s.zip w)) ≤
      2 * 2^s.length := by
  let k := s.count true / 2
  apply Nat.le_of_mul_le_mul_left (c := 4^k) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm (4^k)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (fixed_prefix s r))
  apply Nat.le_trans _ (Nat.mul_le_mul_right (2*2^s.length) (power_budget V r k hk))
  unfold k
  exact Nat.le_of_eq (by ac_rfl)

theorem take_zip (s w : Word) (j : Nat) :
    (s.zip w).take j = (s.take j).zip (w.take j) := by
  induction j generalizing s w with
  | zero => simp
  | succ j ih =>
    cases s <;> cases w <;> simp [ih]

/-- Pass from a prefix count to a count of complete paths by summing
the unused suffix without any restriction on it. -/
theorem fixed_bound (s : Word) (V r j : Nat) (hj : j ≤ s.length)
    (he : rise (16*V) (level s j) = r) :
    2^(V+r) * count s.length (Fails s j r) ≤ 2 * 2^s.length := by
  by_cases hz : r = 0
  · rw [hz]
    apply total_budget
    intro w _
    simp [indicator, zero_impossible]
  have hk : 8*(V+r) ≤ (s.take j).count true / 2 := by
    unfold level rise at he
    omega
  have hfix := short_bound (s.take j) V r hk
  rw [List.length_take, Nat.min_eq_left hj] at hfix
  have h := suffix_candidate j (s.length-j) (2^(V+r)) 2 (Fails s j r)
    (fun _ => ()) (fun _ w => 2^j < 2^r * adj ((s.take j).zip w))
    (fun _ => hfix) (by
      intro p t hp _ he'
      unfold Fails at he'
      have htake : (p ++ t).take j = p := by rw [← hp,List.take_left]
      rw [take_zip,htake] at he'
      exact he')
  rw [Nat.add_sub_of_le hj] at h
  exact h

def AtRise (s : Word) (V r : Nat) (w : Word) : Prop :=
  ∃ j, j ≤ s.length ∧ rise (16*V) (level s j) = r ∧ Fails s j r w

/-- An entire plateau of a given exponent costs only its first test. -/
theorem rise_bound (s : Word) (V r : Nat) :
    2^(V+r) * count s.length (AtRise s V r) ≤ 2 * 2^s.length := by
  by_cases h : ∃ j, j ≤ s.length ∧ rise (16*V) (level s j) = r
  · obtain ⟨j,hj,he⟩ := h
    obtain ⟨i,hi,eq,least⟩ := least_index
      (fun i => rise (16*V) (level s i) = r) j he
    apply Nat.le_trans _ (fixed_bound s V r i (by omega) eq)
    apply Nat.mul_le_mul_left
    apply count_mono
    rintro w _ ⟨k,_,hk,hfail⟩
    have hik : i ≤ k := Nat.le_of_not_gt (fun lt => least k lt hk)
    exact earlier hik hfail
  · apply total_budget
    intro w _
    have hn : ¬ AtRise s V r w := by
      rintro ⟨j,hj,he,_⟩
      exact h ⟨j,hj,he⟩
    simp [indicator,hn]

/-- All prefixes simultaneously. Dividing through by the path count
gives probability at most 4·2^(-V), uniform in the sign schedule. -/
theorem bad_bound (s : Word) (V : Nat) :
    2^V * count s.length (Bad s V) ≤ 4*2^s.length := by
  have hd := dyadic_sum s.length V (2*2^s.length) (s.length+1)
    (AtRise s V) (fun r _ => rise_bound s V r)
  rw [← Nat.mul_assoc 2 2] at hd
  apply Nat.le_trans _ hd
  apply Nat.mul_le_mul_left
  apply count_mono
  rintro w _ ⟨j,hj,hfail⟩
  refine ⟨rise (16*V) (level s j),?_,j,hj,rfl,hfail⟩
  have := level_le s j
  unfold rise
  omega

end TMPrefix
