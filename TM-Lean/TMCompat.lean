import TMAlgebra
import TMContraction
import TMGeometry
import TMPositiveRun
/-!
The column path used in the run estimate and the row path used in the
norm and separation lemmas implement the same ordered integer product.
-/
namespace TMCompat
open TMGeometry
abbrev Matrix := TMAlgebra.Mat Int

def factor (s c : Bool) : Matrix :=
  if c then TMAlgebra.B (coeff s) else TMAlgebra.A (coeff s)

def matrices : Word → Matrix
  | [] => TMAlgebra.I
  | (s,c) :: w => TMAlgebra.mul (factor s c) (matrices w)

def actCol (M : Matrix) (p : Point) : Point :=
  (M.a*p.1 + M.b*p.2, M.c*p.1 + M.d*p.2)
def actRow (M : Matrix) (p : Point) : Point :=
  (p.1*M.a+p.2*M.c,p.1*M.b+p.2*M.d)

theorem col_correct (w : Word) (p : Point) : cols w p = actCol (matrices w) p := by
  induction w with
  | nil => simp [cols, matrices, actCol, TMAlgebra.I]
  | cons letter w ih =>
    obtain ⟨s,c⟩ := letter
    cases c <;> simp [cols, ih, matrices, actCol, factor, colStep,
                       TMAlgebra.A, TMAlgebra.B, TMAlgebra.mul] <;> grind

theorem rows_append (w u : Word) (p : Point) :
    rows (w ++ u) p = rows w (rows u p) := by
  induction w with
  | nil => rfl
  | cons letter w ih => obtain ⟨s,c⟩ := letter; simp [rows, ih]

theorem cols_append (w u : Word) (p : Point) :
    cols (w ++ u) p = cols w (cols u p) := by
  induction w with
  | nil => rfl
  | cons letter w ih => obtain ⟨s,c⟩ := letter; simp [cols, ih]

theorem row_correct (w : Word) (p : Point) :
    rows w.reverse p = actRow (matrices w) p := by
  induction w generalizing p with
  | nil => simp [rows, matrices, actRow, TMAlgebra.I]
  | cons letter w ih =>
    obtain ⟨s,c⟩ := letter
    cases c <;> simp [List.reverse_cons, rows_append, rows, ih, matrices,
      actRow, factor, rowStep, TMAlgebra.A, TMAlgebra.B, TMAlgebra.mul] <;> grind

theorem row_in_paths (w : Word) :
    rows w.reverse ∈ TMContraction.paths (w.map Prod.fst) := by
  induction w with
  | nil => simp [TMContraction.paths]; rfl
  | cons letter w ih =>
    obtain ⟨s,c⟩ := letter
    have eq : rows ((s,c)::w).reverse = rows w.reverse ∘ TMContraction.step s c := by
      funext p
      rw [List.reverse_cons, rows_append]
      rfl
    rw [eq, List.map_cons, TMContraction.paths, List.mem_append]
    cases c
    · exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem product_det (w : Word) :
    (TMContraction.det (actRow (matrices w) (1,0)) (actRow (matrices w) (0,1))).natAbs =
    2 ^ w.length := by
  rw [← row_correct, ← row_correct]
  simpa [TMContraction.e₁, TMContraction.e₂] using
    TMContraction.det_denominator _ _ (row_in_paths w)

theorem run_reverse (w : Word) (p : Point) :
    TMBridge.run (w.map Prod.fst) (w.map Prod.snd).reverse p = cols w.reverse p := by
  induction w generalizing p with
  | nil => rfl
  | cons letter w ih =>
    obtain ⟨s,c⟩ := letter
    simp only [List.map_cons, List.reverse_cons, TMBridge.run, List.dropLast_concat,
      List.getLast?_concat, Option.getD_some, ih, cols_append]
    rfl

theorem hit_correct (w : Word) (v : Nat) (p : Point) :
    TMBridge.hit (w.map Prod.fst) v p (w.map Prod.snd) ↔
    TMKernel.killed v (actCol (matrices w) p) := by
  have h := run_reverse w.reverse p
  simp only [List.map_reverse, List.reverse_reverse, col_correct] at h
  unfold TMBridge.hit
  rw [h]

end TMCompat
