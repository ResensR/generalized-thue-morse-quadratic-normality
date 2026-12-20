import TMEquation11
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-!
§5.3. A finite packing estimate for visits to a translated grid.
Every occupied index reserves U+1 successive places including itself.
The bound counts the possible extension beyond the right endpoint only once.
-/
namespace TMSpacing
open TMEquation11 TMKernel TMError
open scoped Classical

/-- Number of indices satisfying P in the closed interval [a,J]. -/
noncomputable def count (P : ℕ → Prop) (a J : ℕ) : ℕ :=
  ((Finset.Icc a J).filter P).card

theorem spacing_Icc {P : ℕ → Prop} {a J U : ℕ}
    (sep : ∀ i j, a ≤ i → i < j → j ≤ J → P i → P j → U < j-i) :
    (U+1)*count P a J ≤ J+U+1-a := by
  let good := (Finset.Icc a J).filter P
  let tiles := good ×ˢ Finset.range (U+1)
  have mem {i t : ℕ} (h : (i,t) ∈ tiles) : ((a ≤ i ∧ i ≤ J) ∧ P i) ∧ t < U+1 := by
    simpa only [tiles, good, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range] using h
  have hpack : tiles.card ≤ (Finset.Icc a (J+U)).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.1+x.2)
    · rintro ⟨i,t⟩ hi
      obtain ⟨⟨⟨ha,hJ⟩,_⟩,ht⟩ := mem hi
      change i+t ∈ Finset.Icc a (J+U)
      rw [Finset.mem_Icc]
      omega
    · rintro ⟨i,t⟩ hi ⟨j,v⟩ hj eq
      obtain ⟨⟨⟨hai,hiJ⟩,pi⟩,ht⟩ := mem hi
      obtain ⟨⟨⟨haj,hjJ⟩,pj⟩,hv⟩ := mem hj
      change i+t = j+v at eq
      rcases Nat.lt_trichotomy i j with lt | rfl | gt
      · have := sep i j hai lt hjJ pi pj
        omega
      · have : t = v := Nat.add_left_cancel eq
        rw [this]
      · have := sep j i haj gt hiJ pj pi
        omega
  rw [Nat.mul_comm]
  simpa only [tiles, good, count, Finset.card_product, Finset.card_range,
    Nat.card_Icc] using hpack

theorem spacing {P : ℕ → Prop} {J U : ℕ}
    (sep : ∀ i j, 1 ≤ i → i < j → j ≤ J → P i → P j → U < j-i) :
    (U+1)*count P 1 J ≤ J+U := by
  simpa using spacing_Icc sep

/-- Visits of the sequence x to the coarse grid translated by a fixed w. -/
noncomputable def nearCount (x : ℕ → Col) (w : Col) (V R m a J : ℕ) : ℕ :=
  count (fun i => nearGrid V R m (sub (x i) w)) a J

/-- Use the higher index and the positive lag, as in the long-run criterion. -/
theorem near_bound {x : ℕ → Col} {w : Col} {V R m a J U : ℕ}
    (sep : ∀ i u, 0 < u → u ≤ U → u ≤ i → a ≤ i-u → i ≤ J →
      nearGrid V R m (sub (x i) w) → nearGrid V R m (sub (x (i-u)) w) → False) :
    (U+1)*nearCount x w V R m a J ≤ J+U+1-a := by
  apply spacing_Icc
  intro i j hai hij hjJ pi pj
  apply Nat.lt_of_not_ge
  intro small
  have eq : j-(j-i) = i := by omega
  apply sep j (j-i) (by omega) small (by omega) (by omega) hjJ pj
  rw [eq]
  exact pi

end TMSpacing
