import TMSeries

noncomputable section
namespace TMNormal
open Filter Topology

/-- Value of a length-l word starting after j digits, with leading zeros allowed. -/
def block (b : ℕ) (x : ℝ) (j l : ℕ) : ℕ :=
  ⌊(b:ℝ)^l * Int.fract ((b:ℝ)^j * x)⌋₊

def hit (b : ℕ) (x : ℝ) (l w j : ℕ) : ℝ :=
  if block b x j l = w then 1 else 0

def freq (b : ℕ) (x : ℝ) (l w N : ℕ) : ℝ :=
  (∑ j ∈ Finset.range N, hit b x l w j) / (N:ℝ)

def Normal (b : ℕ) (x : ℝ) : Prop :=
  ∀ l w : ℕ, w < b^l → Tendsto (freq b x l w) atTop (𝓝 ((1:ℝ) / (b:ℝ)^l))

def Dyadic (b : ℕ) (x : ℝ) : Prop :=
  ∀ l w : ℕ, w < b^l → Tendsto (fun k : ℕ => freq b x l w (2^k)) atTop (𝓝 ((1:ℝ) / (b:ℝ)^l))

def quad (a d e : ℚ) (x : ℝ) : ℝ := (a:ℝ)*x^2 + (d:ℝ)*x + e

end TMNormal
