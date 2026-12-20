import TMKernel
import TMSelector

/-!
Connect the actual A/B column maps to the suffix-counting lemma.
Signs and branch bits in the public theorems are in product order,
so the last bit acts on the column first. All bounds count words,
including different words which happen to yield the same matrix.
-/
namespace TMBridge
open TMSelector TMKernel

def run : List Bool → Word → Col → Col
  | [], _, p => p
  | a :: s, bits, p =>
    run s bits.dropLast (step a (bits.getLast?.getD false) p)

def hit (s : List Bool) (v : Nat) (p : Col) (bits : Word) : Prop :=
  killed v (run s.reverse bits p)

theorem count_run (s : List Bool) (v : Nat) (p : Col) :
    count s.length (fun bits => killed v (run s bits p)) = hits s v p := by
  induction s generalizing p with
  | nil =>
    rw [count, List.length_nil, total, run, hits]
    split
    · next h => exact indicator_of_true h
    · next h => exact indicator_of_false h
  | cons a s ih =>
    rw [count, List.length_cons, total, hits]
    simp only [run, List.dropLast_concat, List.getLast?_concat, Option.getD_some]
    rw [← ih, ← ih]
    rfl

theorem count_hit (s : List Bool) (v : Nat) (p : Col) :
    count s.length (hit s v p) = hits s.reverse v p := by
  have h := count_run s.reverse v p
  rw [List.length_reverse] at h
  exact h

theorem prefix_bound (s : List Bool) (v : Nat) (p : Col)
    (h : p.1 % 2 = 1 ∨ p.2 % 2 = 1) :
    2^v * count s.length (hit s v p) ≤ 2^s.length := by
  rw [count_hit]
  simpa only [List.length_reverse] using scaled_bound s.reverse v p h

theorem run_odd (s : List Bool) (bits : Word) (p : Col) (h : bothOdd p) :
    bothOdd (run s bits p) := by
  induction s generalizing bits p with
  | nil => exact h
  | cons a s ih =>
    rw [run]
    apply ih
    have hs (c : Bool) : bothOdd (step a c p) := by
      unfold bothOdd at *
      cases a <;> cases c <;> simp [step] <;> omega
    exact hs _

theorem odd_sum_of_hit (s : List Bool) (v : Nat) (p : Col) (bits : Word)
    (hp : p.1 % 2 = 1 ∨ p.2 % 2 = 1) (h : hit s (v+1) p bits) :
    (p.1+p.2)%2 = 1 := by
  apply mixed_sum
  intro he
  have ho : bothOdd p := by unfold bothOdd; omega
  have hout := (run_odd s.reverse bits p ho).1
  have hd : (2:Int) ∣ (2:Int)^(v+1) := by
    rw [Int.pow_succ, Int.mul_comm]; exact Int.dvd_mul_right _ _
  have hu := Int.dvd_trans hd h.1
  omega

/-- A signed rational number with a positive denominator. -/
structure Fraction where
  num : Int
  den : Int
  pos : den > 0

def nearest (r : Fraction) := (2*r.num + r.den) / (2*r.den)

/-- The argument is within strictly less than 1/2 of the indicated integer.
It is already scaled by 2^(W+1). -/
def near (r : Fraction) (u : Int) : Prop :=
  -r.den < 2*r.num - 2*r.den*u ∧ 2*r.num - 2*r.den*u < r.den

theorem round_near (r : Fraction) (u : Int) (h : near r u) :
    nearest r = u := by
  unfold nearest
  have := r.pos
  have pos : 0 < 2*r.den := by omega
  unfold near at h
  apply Int.le_antisymm
  · rw [Int.ediv_le_iff_le_mul pos, Int.mul_comm u]; omega
  · rw [Int.le_ediv_iff_mul_le pos, Int.mul_comm u]; omega

/-- A sufficient geometric certificate for a first threshold crossing in
a run [a,b]. Scalar observations use only bits after b. Observations of the
two individual coordinates may use the whole suffix after the crossing j.
Rounding the sum of the coordinates may introduce an extra even
integer after scaling by 2^(W+1), since the coordinates and the sum
can be lifted to representatives of the circle separately. -/
def covers (s : Word) (a b W : Nat) (E : Word → Prop)
    (scalar : Word → Nat → Fraction) (coord : Nat → Word → Fraction × Fraction) : Prop :=
  ∀ x z : Word, x.length = b → z.length = s.length - b → E (x ++ z) →
  ∃ j p, a ≤ j ∧ j ≤ b ∧
    (p.1 % 2 = (1:Int) ∨ p.2 % 2 = (1:Int)) ∧
    hit (s.take j) (W+1) p (x.take j) ∧
    near (coord j (x.drop j ++ z)).1 p.1 ∧
    near (coord j (x.drop j ++ z)).2 p.2 ∧
    (∃ u, near (scalar z j) (p.1 + p.2 + 2*u)) ∧
    ∀ i, a ≤ i → i < j → ∃ t, near (scalar z i) (2*t)

/-- A whole run costs at most 2^(-W-1), with no run-length factor.
The certificate is deterministic. No probability-independence assumption
on E and no fixed-point counting hypothesis is needed. -/
theorem block_bound (s : Word) (a b W : Nat) (hb : b ≤ s.length)
    (E : Word → Prop) (scalar : Word → Nat → Fraction)
    (coord : Nat → Word → Fraction × Fraction)
    (h : covers s a b W E scalar coord) :
    2^(W+1) * count s.length E ≤ 2^s.length := by
  let test := fun z i => nearest (scalar z i) % 2 = 1
  let cand := fun j t => (nearest (coord j t).1, nearest (coord j t).2)
  let active := fun (j : Nat) (p : Col) (w : Word) =>
    (p.1%2 = 1 ∨ p.2%2 = 1) ∧ hit (s.take j) (W+1) p w
  suffices hh : 2^(W+1) * count s.length E ≤ 1 * 2^s.length by simpa using hh
  apply first_trigger_block a b s.length _ 1 hb E test cand active
  · intro j _ hj p
    have len : (s.take j).length = j := by simp [Nat.min_eq_left (Nat.le_trans hj hb)]
    by_cases hprim : p.1%2 = 1 ∨ p.2%2 = 1
    · have hh := prefix_bound (s.take j) (W+1) p hprim
      rw [len] at hh
      simpa [active, hprim] using hh
    · have eq : count j (active j p) = 0 := by
        have hz : 1 * count j (active j p) ≤ 0 * 2^j := by
          apply total_budget
          intro w _
          simp [active, hprim, indicator]
        omega
      simp [eq]
  · intro x z hx hz he
    obtain ⟨j,p,haj,hjb,hp,hh,hu,hv,hs,hi⟩ := h x z hx hz he
    refine ⟨j, ⟨haj,hjb,?_,?_⟩, ?_⟩
    · unfold test
      obtain ⟨u,huu⟩ := hs
      rw [round_near _ _ huu]
      have hodd := odd_sum_of_hit _ _ _ _ hp hh
      omega
    · intro i hai hij
      obtain ⟨t,ht⟩ := hi i hai hij
      unfold test
      rw [round_near _ _ ht]
      omega
    · simp only [cand, round_near _ _ hu, round_near _ _ hv]
      exact ⟨hp,hh⟩

end TMBridge
