import TMShapeCount
import TMQuadForm
import TMAllLengths

/-!
# Polynomial images, §7.1
An elementary substitute for the entropy argument on the real side.
Split indices into residue classes modulo a fixed dyadic number at least
the word length. The source is normal on each such progression. A fixed
number of candidate source words suffices on each progression, giving a
uniform cylinder cap. The disjoint-block variance lemma removes the cap.
-/
noncomputable section
namespace TMTransfer
open TMProduct TMNormal TMShapeCount TMAllLengths Filter Topology Finset

variable {b : ℕ}

theorem source (hb : 2 ≤ b) {x : ℝ} (hx : Normal b x) : APBound b x := by
  intro r L hL l w hw
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hlt : 1 / (b:ℝ)^l < 2 / (b:ℝ)^l :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  exact ((ap hb hx r L hL hw).eventually (gt_mem_nhds hlt)).mono (fun _ h => h.le)

/-- Transfer normality across a nonzero integral multiple of the source
plus a fixed signed digit expansion. -/
theorem affine (hb : 2 ≤ b) (ε : ℕ → Bool) {A B C D : ℤ} {x z : ℝ}
    (ha : A ≠ 0) (h : (D:ℝ)*z = A*x + B*τ b ε + C) (hx : Normal b x) :
    Normal b z := by
  apply dominated hb (4*(TMCarry.codes A B D).card)
  intro l w _ δ hδ
  filter_upwards [code_count hb ε ha h (source hb hx) l w] with N hn
  exact hn.trans (le_add_of_nonneg_right hδ.le)

theorem transfer (hb : 2 ≤ b) (ε : ℕ → Bool) (a d e : ℚ) (ha : a ≠ 0)
    (hx : Normal b (τ b ε ^ 2)) : Normal b (quad a d e (TMSeries.c b ε)) := by
  obtain ⟨A,B,C,D,hA,_,h⟩ := TMQuadForm.reduce b hb ε a d e ha
  exact affine hb ε hA h hx

end TMTransfer
