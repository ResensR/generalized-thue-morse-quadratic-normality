import TMSignedBlocks

/-! Recover the input word from the output word using two bounded
integers and one of the four signed shapes. No coprimality is needed. -/
noncomputable section
namespace TMCarry
open TMProduct TMNormal TMSignedBlocks Finset

def radius (A B D : ℤ) := |A|+|B|+|D|

def mask (A B D : ℤ) := Finset.Icc (-(radius A B D)) (radius A B D)

def codes (A B D : ℤ) := (univ : Finset (Bool × Bool)) ×ˢ (mask A B D ×ˢ mask A B D)

def decode (b : ℕ) (ε : ℕ → Bool) (A B D : ℤ) (k r l w : ℕ)
    (m : (Bool × Bool) × ℤ × ℤ) : ℕ :=
  ((D*w - B*shape b ε k r l m.1 + (b:ℤ)^l*m.2.1 - m.2.2) / A).toNat

private theorem capped {A B D n : ℤ} {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h : (n:ℝ) = A*x+B*y-D*z) : n ∈ mask A B D := by
  have hh : |(n:ℝ)| ≤ (radius A B D:ℝ) := by
    rw [h]
    apply le_trans (abs_sub _ _)
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    simp only [radius,Int.cast_add,Int.cast_abs,abs_mul]
    exact add_le_add (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hx)
      (mul_le_of_le_one_right (abs_nonneg _) hy))
      (mul_le_of_le_one_right (abs_nonneg _) hz)
  exact mem_Icc.mpr (abs_le.mp (show |n| ≤ radius A B D by exact_mod_cast hh))

private theorem trunc (b : ℕ) (x : ℝ) (j l : ℕ) :
    |(b:ℝ)^(j+l)*x - ((b:ℝ)^l*⌊(b:ℝ)^j*x⌋ + block b x j l)| ≤ 1 := by
  have he : (b:ℝ)^(j+l)*x - ((b:ℝ)^l*⌊(b:ℝ)^j*x⌋ + block b x j l) =
      (b:ℝ)^l * Int.fract ((b:ℝ)^j*x) - block b x j l := by
    rw [Int.fract, pow_add]
    ring
  rw [he,block]
  have h1 := Nat.floor_le (show 0 ≤ (b:ℝ)^l * Int.fract ((b:ℝ)^j*x) from
    mul_nonneg (by positivity) (Int.fract_nonneg _))
  have h2 := Nat.lt_floor_add_one ((b:ℝ)^l * Int.fract ((b:ℝ)^j*x))
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

theorem recover {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) {A B C D : ℤ} {x z : ℝ}
    (ha : A ≠ 0) (h : (D:ℝ)*z = A*x + B*τ b ε + C)
    {k r l : ℕ} (hr : r < 2^k) (hl : l ≤ 2^k) (d : ℕ) :
    ∃ m ∈ codes A B D, block b x (r+2^k*d) l =
      decode b ε A B D k r l (block b z (r+2^k*d) l) m := by
  let j := r+2^k*d
  let n := D*⌊(b:ℝ)^j*z⌋-A*⌊(b:ℝ)^j*x⌋-B*word b ε 0 j-C*(b:ℤ)^j
  let e := D*block b z j l - A*block b x j l - B*word b ε j l + (b:ℤ)^l*n
  have hn : n ∈ mask A B D := by
    apply capped (x:=Int.fract ((b:ℝ)^j*x)) (y:=(b:ℝ)^j*τ b ε - word b ε 0 j)
      (z:=Int.fract ((b:ℝ)^j*z)) _ (approx_word hb ε j)
    · rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    · unfold n
      rw [Int.fract,Int.fract]
      push_cast
      linear_combination (b:ℝ)^j*h
    · rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
  have he : e ∈ mask A B D := by
    apply capped (trunc b x j l) (approx_word hb ε (j+l)) (trunc b z j l)
    unfold e n
    rw [word_add b ε j l,pow_add (b:ℝ) j l]
    push_cast
    linear_combination (b:ℝ)^j*(b:ℝ)^l*h
  obtain ⟨s,hs⟩ := four b ε hr hl d
  change word b ε j l = _ at hs
  refine ⟨(s,n,e), mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hn,he⟩⟩,?_⟩
  change block b x j l = decode b ε A B D k r l (block b z j l) (s,n,e)
  simp only [decode,← hs]
  rw [show D*↑(block b z j l)-B*word b ε j l+(b:ℤ)^l*n-e =
    (block b x j l:ℤ)*A by unfold e; ring,Int.mul_ediv_cancel _ ha, Int.toNat_natCast]

end TMCarry
