import TMFull
/-!
Independent statement check. Spell out the count and the series in this file,
so a change of normalization, quantifiers, or endpoints breaks this check.
-/
open Filter Topology
open scoped BigOperators

example (b : ℕ) (hb : 2 ≤ b) (ε : ℕ → Bool) (a d c : ℚ) (ha : a ≠ 0) :
    let x := ∑' j : ℕ, ((TMGenerator.bit ε j).toNat : ℝ) / (b:ℝ)^(j+1)
    let y := (a:ℝ)*x^2+(d:ℝ)*x+(c:ℝ)
    (∀ l w : ℕ, w < b^l →
      Tendsto (fun N : ℕ => (((Finset.range N).filter (fun j => ∀ t < l,
        ⌊(b:ℝ)^1 * Int.fract ((b:ℝ)^(j+t)*y)⌋₊ = w / b^(l-1-t) % b)).card : ℝ) / N)
        atTop (𝓝 (1/(b:ℝ)^l))) ↔ ∀ n : ℕ, ∃ k ≥ n, ε k = true := by
  exact TMMain.generated hb ε a d c ha

#print TMGenerator.stage
#print TMGenerator.bit
#print TMGenerator.read
#print TMNormal.Normal
#print TMWord.wordFreq
#print TMLowBase.Image
#print TMLowWord.wordFreq
#check TMMain.generated
#check TMMain.square
#check TMMain.classical_square
#check TMMain.uniform_iff
#check TMFull.marginals
#check TMFull.low_square
