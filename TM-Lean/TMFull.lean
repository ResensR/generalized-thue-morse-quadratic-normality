import TMMain
import TMLowMain
import TMLowWord
import TMLowIntegral

/-! The two marginal assertions of Theorem 1. Low-side words are encoded
least significant digit first. High and low words are tested separately. -/
namespace TMFull
open Filter Topology TMLowBase TMLowForm

/-- Real P(t)=a t²+d t+c. Low-side Q(t)=(A t²+B t+C)/D in the
inverse-limit ring whenever the divisibility tests of Image hold.
Both counts are literal numbers of overlapping words divided by N. -/
theorem marginals {b : ℕ} (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hi : ∀ ε ∈ K, ∀ n : ℕ, ∃ k ≥ n, ε k = true)
    (a d c : ℚ) (ha : a ≠ 0) (A B C D : ℤ) (hA : A ≠ 0) (hD : D ≠ 0)
    (l w : ℕ) (hw : w < b^l) (δ : ℝ) (hd : 0 < δ) :
    (∀ᶠ N in atTop, ∀ ε ∈ K,
      |TMWord.wordFreq b (TMNormal.quad a d c (TMGenerator.read b ε)) l w N -
        1/(b:ℝ)^l| < δ ∧
      ∀ z : ℕ → ℤ, Image b ε A B C D z →
        |TMLowWord.wordFreq b z l w N - 1/(b:ℝ)^l| < δ) ∧
    (∀ ε ∈ K, (∃ z, Image b ε A B C D z) ↔
      ∀ n : ℕ, (Int.gcd D ((b:ℤ)^n):ℤ) ∣ A*raw b ε n^2+B*raw b ε n+C) := by
  refine ⟨?_,fun ε _ => TMLowIntegral.criterion hb ε A B C D hD⟩
  have h := (TMMain.uniform_iff hb K a d c ha).mpr (by rw [hc.isClosed.closure_eq]; exact hi)
  filter_upwards [h l w hw δ hd, TMLowMain.uniform hb K hc hi A B C D hA l w hw δ hd]
    with N hn hl
  intro ε he
  constructor
  · rw [TMGenerator.read_eq,← TMWord.freq_eq hb _ l w hw N]
    exact hn ε he
  · intro z hz
    rw [← TMLowWord.freq_eq hb z hz.1 l w hw N]
    exact hl ε he z hz

/-- Unconditional witness on the low side for the square. -/
theorem low_square {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool)
    (hi : ∀ n : ℕ, ∃ k ≥ n, ε k = true) (l w : ℕ) (hw : w < b^l) :
    Tendsto (TMLowWord.wordFreq b (fun n => (raw b ε n)^2) l w)
      atTop (𝓝 (1/(b:ℝ)^l)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have hs : ∀ e ∈ ({ε} : Set (ℕ → Bool)), ∀ n : ℕ, ∃ k ≥ n, e k = true := by
    simpa using hi
  have hz : Image b ε 1 0 0 1 (fun n => (raw b ε n)^2) := by
    simpa using TMLowIntegral.integer_image b ε 1 0 0
  filter_upwards [(marginals hb _ isCompact_singleton hs 1 0 0 one_ne_zero
    1 0 0 1 one_ne_zero one_ne_zero l w hw δ hd).1] with N hN
  rw [Real.dist_eq]
  exact (hN ε rfl).2 _ hz

end TMFull
