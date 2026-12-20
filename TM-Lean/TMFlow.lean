import TMFrequency
import TMProduct
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Moment descent on the tree of limiting Fourier coefficients. -/
noncomputable section
namespace TMFlow
open TMGeometry TMFrequency TMDiscard Finset
open scoped Classical BigOperators

abbrev Path (n : ℕ) := Fin n → Bool

theorem prod_mean {I J K : Type} [Fintype I] [Fintype J] [AddCommMonoid K]
    [Module ℚ≥0 K] (f : I × J → K) :
    (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← univ_product_univ,expect_product]

theorem head {K : Type} [Field K] [CharZero K] (n : ℕ) (f : List Bool → K) :
    (𝔼 x : Path (n+1), f (List.ofFn x)) =
    ((𝔼 x : Path n, f (false :: List.ofFn x)) +
     (𝔼 x : Path n, f (true :: List.ofFn x))) / 2 := by
  let e : Bool × Path n ≃ Path (n+1) := Fin.consEquiv (fun _ => Bool)
  rw [← Fintype.expect_equiv e (fun v => f (v.1 :: List.ofFn v.2)) _
    (by intro v; simp [e,List.ofFn_succ,Fin.consEquiv_apply])]
  rw [prod_mean,expect_eq_sum_div_card,Fintype.sum_bool,card_univ,Fintype.card_bool]
  simp [add_comm]

theorem prob (n : ℕ) (P : List Bool → Prop) :
    (𝔼 x : Path n, if P (List.ofFn x) then (1:ℝ) else 0) =
      (TMSelector.count n P : ℝ) / 2^n := by
  induction n generalizing P with
  | zero => simp [TMSelector.count,TMSelector.total,TMSelector.indicator]
  | succ n ih =>
    rw [head n (fun w => if P w then (1:ℝ) else 0),ih (fun w => P (false::w)),
       ih (fun w => P (true::w))]
    unfold TMSelector.count
    rw [TMMarkov.total_head, Nat.cast_add,pow_succ]
    simp only [← add_div]
    ring

def row (s : ℕ → Bool) (t n : ℕ) (x : Path n) (p : Point) :=
  act (signs (fun j => s (t+j)) n) (List.ofFn x) p

theorem row_nz (s : ℕ → Bool) (t n : ℕ) (x : Path n) (p : Point) (hp : p ≠ (0,0)) :
    row s t n x p ≠ (0,0) := rows_nonzero _ hp

theorem row_sub (s : ℕ → Bool) (t n : ℕ) (x : Path n) (p q : Point) :
    row s t n x (p-q) = row s t n x p - row s t n x q := by
  suffices ∀ w : TMGeometry.Word, rows w (p-q) = rows w p - rows w q by exact this _
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨s,c⟩ := a
    rw [rows,rows,rows,ih]
    cases c <;> simp [rowStep,Prod.sub_def,mul_sub] <;> abel

def E {ι : Type} [Fintype ι] (φ : Point → ℂ) (h : ι → Point) : ℝ :=
  𝔼 i, 𝔼 j, (φ (h i - h j)).re

def dil (b m : ℕ) (p : Point) := TMError.scale ((b:ℤ)^m) p

def thin {ι : Type} [Fintype ι] (f : ι → Point) (η : ℝ) (C M : ℕ) :=
  ∃ g : ι → Prop,
  (𝔼 i, if ¬g i then (1:ℝ) else 0) ≤ η ∧
  ∀ t : Point, (M:ℝ)^2*(𝔼 i, if g i ∧ TMProject.congr M (f i) t then (1:ℝ) else 0) ≤ C

structure System (b : ℕ) where
  s : ℕ → Bool
  φ : ℕ → Point → ℂ
  step : ∀ t p, φ t p =
    (φ (t+1) (rowStep (s t) false p)+φ (t+1) (rowStep (s t) true p))/2
  shift : ∀ t p, φ t (TMError.scale b p) = φ t p
  bound : ∀ t {ι : Type} [Fintype ι] [Nonempty ι] (h : ι → Point),
    ‖𝔼 i, φ t (h i)‖^2 ≤ E (φ t) h ∧ E (φ t) h ≤ 1
  mix : ∀ t {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (h : ι × κ → Point),
    E (φ t) h ≤ 𝔼 i, E (φ t) (fun a => h (i,a))
  decay : ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ C : ℕ, ∃ B : ℕ,
    ∀ t m : ℕ, B ≤ b^m → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (h : ι → Point),
      thin h δ C (b^m) → ∃ l : ℕ, 0 < l ∧
      E (φ t) (fun z : Fin l × ι => dil b (m*z.1.val) (h z.2)) ≤ 3/4 * E (φ t) h + 20*δ

variable {b : ℕ} (S : System b)

theorem pull (t n : ℕ) (p : Point) :
    S.φ t p = 𝔼 x : Path n, S.φ (t+n) (row S.s t n x p) := by
  induction n generalizing t p with
  | zero => simp [row,act,signs,rows]
  | succ n ih =>
    have hs : signs (fun j => S.s (t+j)) (n+1) =
        S.s t :: signs (fun j => S.s (t+1+j)) n := by
      simp [signs,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.add_right_comm, Nat.add_assoc]
    rw [S.step t p, ih (t+1) (rowStep (S.s t) false p), ih (t+1) (rowStep (S.s t) true p)]
    unfold row act
    rw [hs,head n (fun w => S.φ (t+(n+1)) (rows ((S.s t :: signs (fun j => S.s (t+1+j)) n).zip w).reverse p))]
    simp [TMCompat.rows_append,rows,show t+1+n=t+(n+1) by omega]

theorem power (t n : ℕ) (p : Point) : S.φ t (dil b n p) = S.φ t p := by
  induction n with
  | zero => simp [dil,TMError.scale]
  | succ n ih =>
    rw [show dil b (n+1) p = TMError.scale b (dil b n p) by
      simp [dil,TMError.scale,pow_succ',mul_assoc],S.shift,ih]

end TMFlow
