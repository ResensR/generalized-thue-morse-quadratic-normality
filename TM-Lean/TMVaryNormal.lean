import TMNormal
noncomputable section
namespace TMVaryNormal
open Filter TMNormal

def Normal (b : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ l w : ℕ, w < b^l → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ N in atTop, ∀ i, |freq b (x i) l w N - 1/(b:ℝ)^l| < δ

def Dyadic (b : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ l w : ℕ, w < b^l → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ k : ℕ in atTop, ∀ i, |freq b (x i) l w (2^k) - 1/(b:ℝ)^l| < δ

end TMVaryNormal
