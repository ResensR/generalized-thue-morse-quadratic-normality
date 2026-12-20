import TMAxes
import TMTopological
import TMVaryWeyl
import TMVaryTransfer
import TMReadDigits

/-! Main theorem, real side. No Fourier, mixing, sparsity, or entropy
hypothesis appears in the public normality statements. -/
namespace TMMain
open Filter Topology TMNormal TMProduct TMIrrational
variable {b : ℕ}

/-- The signed square first, with a separate mask at every sample. -/
theorem signed (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hi : ∀ ε ∈ K, Infinite ε) (e : ℕ → ℕ → Bool) (he : ∀ i, e i ∈ K) :
    TMVaryNormal.Normal b (fun i => τ b (e i)^2) := by
  apply TMVaryLengths.all_lengths hb
  apply TMVaryWeyl.dyadic hb
  intro h hh σ r hr
  apply TMVaryOrbit.vanish hb (fun i => e (σ i)) r hr h
  simpa only [TMFourierOrbit.value,mul_zero,add_zero] using
    TMAxes.vanish hb K hc hi (fun i => e (σ i)) (fun i => he (σ i)) r hr
      (h,0) (TMEnd.axis h hh)

/-- Uniform word frequencies hold exactly when the closure contains no
eventually-copy mask. The family need not be closed or countable. -/
theorem uniform_iff (hb : 2 ≤ b) (E : Set (ℕ → Bool)) (a d c : ℚ) (ha : a ≠ 0) :
    TMTopological.Uniform b E a d c ↔ ∀ ε ∈ closure E, Infinite ε := by
  refine ⟨TMTopological.necessary hb E a d c,?_⟩
  intro hi
  apply TMTopological.uniform
  intro e he
  exact TMVaryTransfer.transfer hb e a d c ha
    (signed hb (closure E) isClosed_closure.isCompact hi e he)

theorem count_iff (hb : 2 ≤ b) (E : Set (ℕ → Bool)) (a d c : ℚ) (ha : a ≠ 0) :
    TMTopological.Uniform b E a d c ↔
      ∀ M : ℕ, ∀ᶠ n in atTop, ∀ ε ∈ E, M ≤ TMWindows.negatives ε n :=
  (uniform_iff hb E a d c ha).trans (TMTopological.criterion E)

/-- The real number is defined by its convergent binary-digit series in base b.
The frequency of a word uses every possible starting position, with overlaps. -/
theorem normal_iff (hb : 2 ≤ b) (ε : ℕ → Bool) (a d c : ℚ) (ha : a ≠ 0) :
    Normal b (quad a d c (TMSeries.c b ε)) ↔ Infinite ε := by
  refine ⟨fun hn => by_contradiction (fun hf => TMFiniteRule.finite hb ε hf a d c hn),?_⟩
  intro hi
  have hu := (uniform_iff hb {ε} a d c ha).mpr (by simpa using hi)
  intro l w hw
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [hu l w hw δ hd] with N hN
  rw [Real.dist_eq]
  exact hN ε rfl

/-- Literal statement for the recursively generated word. -/
theorem generated (hb : 2 ≤ b) (ε : ℕ → Bool) (a d c : ℚ) (ha : a ≠ 0) :
    (∀ l w : ℕ, w < b^l →
      Tendsto (TMWord.wordFreq b (quad a d c (TMGenerator.read b ε)) l w)
        atTop (𝓝 (1/(b:ℝ)^l))) ↔ (∀ n : ℕ, ∃ k ≥ n, ε k = true) := by
  rw [TMGenerator.read_eq,← TMWord.normal_iff hb]
  exact normal_iff hb ε a d c ha

theorem square (hb : 2 ≤ b) (ε : ℕ → Bool) :
    Normal b (TMGenerator.read b ε ^ 2) ↔ (∀ n : ℕ, ∃ k ≥ n, ε k = true) := by
  rw [TMGenerator.read_eq]
  simpa [quad,TMIrrational.Infinite] using normal_iff hb ε 1 0 0 one_ne_zero

theorem classical_square (hb : 2 ≤ b) :
    Normal b (TMGenerator.read b (fun _ => true) ^ 2) :=
  (square hb _).mpr (fun n => ⟨n,le_rfl,rfl⟩)

end TMMain
