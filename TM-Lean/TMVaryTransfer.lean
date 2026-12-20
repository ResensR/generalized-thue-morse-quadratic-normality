import TMShapeCount
import TMQuadForm
import TMVaryLengths

/-! Transfer on any countably indexed family of masks. The codebook and
the denominator do not grow with the index, the observed word, or the
word length. The actual decoding map may depend on the mask. -/
noncomputable section
namespace TMVaryTransfer
open TMProduct TMShapeCount TMVaryLengths Filter Topology Finset

variable {b : ℕ}

theorem source (hb : 2 ≤ b) {x : ℕ → ℝ} (hx : TMVaryNormal.Normal b x) :
    FamilyAP b x := by
  intro r L hL l w hw
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hp' : 0 < 1 / (b:ℝ)^l := by positivity
  filter_upwards [ap hb hx r L hL hw _ hp'] with N hn
  intro i
  have ht := (abs_lt.mp (hn i)).2
  rw [show 2/(b:ℝ)^l = 1/(b:ℝ)^l + 1/(b:ℝ)^l by ring]
  exact ((sub_lt_iff_lt_add.mp ht)).le

theorem affine (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) {A B C D : ℤ} {x z : ℕ → ℝ}
    (ha : A ≠ 0) (h : ∀ i, (D:ℝ)*z i = A*x i + B*τ b (e i) + C)
    (hx : TMVaryNormal.Normal b x) : TMVaryNormal.Normal b z := by
  apply dominated hb (4*(TMCarry.codes A B D).card)
  exact fun l w _ => code_family hb e ha h (source hb hx) l w

theorem transfer (hb : 2 ≤ b) (e : ℕ → ℕ → Bool)
    (a d c : ℚ) (ha : a ≠ 0) (hx : TMVaryNormal.Normal b (fun i => τ b (e i)^2)) :
    TMVaryNormal.Normal b (fun i => TMNormal.quad a d c (TMSeries.c b (e i))) := by
  obtain ⟨A,B,C,D,hA,_,h⟩ := TMQuadForm.reduce_all b hb a d c ha
  exact affine hb e (A:=A) (B:=B) (C:=C) (D:=D) hA (fun i => h (e i)) hx

end TMVaryTransfer
