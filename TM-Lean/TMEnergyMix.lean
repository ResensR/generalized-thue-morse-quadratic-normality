import TMShared
import Mathlib.Data.ZMod.Basic

/-! Exact mixture and quadratic bounds for uniform final positions (§5.3). -/
noncomputable section
namespace TMEnergyMix
open TMSelector TMPhysical Finset
open scoped Classical

theorem icc (n : ℕ) : Icc 1 n = Ico 1 (n+1) := by
  ext i
  simp only [mem_Icc,mem_Ico]
  omega

theorem sum_split (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Icc 1 (n*2), f i) =
      (∑ i ∈ Icc 1 n, f i) + ∑ i ∈ Icc 1 n, f (n+i) := by
  rw [icc,icc,sum_Ico_add,show 1+n=n+1 by omega,show n+1+n=n*2+1 by omega]
  exact (sum_Ico_consecutive f (by omega) (by omega)).symm

theorem mixture (n l : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Icc 1 (2^(n+l)), f i) =
      total l (fun w => ∑ i ∈ Icc 1 (2^n), f (i+offset n w)) := by
  induction l generalizing f with
  | zero => simp [total, offset]
  | succ l ih =>
    rw [← Nat.add_assoc,pow_succ,sum_split,TMMarkov.total_head,ih,ih]
    congr 1
    · simp [offset]
    · apply Nat.le_antisymm <;> apply total_mono <;> intro w hw <;>
        simp [offset,hw,Nat.add_left_comm]

theorem total_sq (l : ℕ) (f : Word → ℕ) :
    (total l f)^2 ≤ 2^l * total l (fun w => (f w)^2) := by
  induction l generalizing f with
  | zero => simp [total]
  | succ l ih =>
    rw [total,total,pow_succ]
    let g := fun w => f (w ++ [false])
    let h := fun w => f (w ++ [true])
    have base (a b : ℕ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
      nlinarith [sq_nonneg ((a:ℤ)-b)]
    apply le_trans (base _ _)
    apply le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add (ih g) (ih h)))
    dsimp [g,h]
    rw [← Nat.mul_add,mul_left_comm,← mul_assoc,pow_succ]

theorem sum_total {ι : Type*} (s : Finset ι) (l : ℕ) (f : ι → Word → ℕ) :
    (∑ i ∈ s, total l (f i)) = total l (fun w => ∑ i ∈ s, f i w) := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    simp only [total,sum_add_distrib]
    rw [ih (fun i w => f i (w++[false])),ih (fun i w => f i (w++[true]))]

variable {α : Type*} [Fintype α]

def mass (n : ℕ) (bin : ℕ → α) (x : α) :=
  ∑ i ∈ Icc 1 n, indicator (bin i = x)

def energy (n : ℕ) (bin : ℕ → α) :=
  ∑ x, (mass n bin x)^2

theorem mass_sum (n : ℕ) (bin : ℕ → α) (g : α → ℕ) :
    (∑ x, mass n bin x * g x) = ∑ i ∈ Icc 1 n, g (bin i) := by
  unfold mass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [indicator]

theorem energy_pair (n : ℕ) (bin : ℕ → α) :
    energy n bin = ∑ j ∈ Icc 1 n, ∑ i ∈ Icc 1 n, indicator (bin i = bin j) := by
  unfold energy
  simp only [sq]
  exact mass_sum n bin (mass n bin)

theorem energy_mix (n l : ℕ) (bin : ℕ → α) :
    energy (2^(n+l)) bin ≤ 2^l * total l
      (fun w => energy (2^n) (fun i => bin (i+offset n w))) := by
  unfold energy mass
  rw [← sum_total univ l (fun x w => (∑ i ∈ Icc 1 (2^n),
    indicator (bin (i+offset n w) = x))^2),mul_sum]
  apply sum_le_sum
  intro x _
  rw [mixture]
  apply total_sq

theorem energy_shared (n l : ℕ) (bin : ℕ → α) (E : ℕ → ℕ → Word → Prop)
    (he : ∀ i j w, bin (i+offset n w) = bin (j+offset n w) → E i j w) :
    energy (2^(n+l)) bin ≤ 2^l *
      ∑ j ∈ Icc 1 (2^n), ∑ i ∈ Icc 1 (2^n), count l (E i j) := by
  apply le_trans (energy_mix _ _ _)
  apply Nat.mul_le_mul_left
  unfold count
  simp_rw [sum_total]
  apply total_mono
  intro w _
  rw [energy_pair]
  exact sum_le_sum fun j _ => sum_le_sum fun i _ => by
    by_cases h : bin (i+offset n w) = bin (j+offset n w)
    · simp [h,indicator,he _ _ _ h]
    · simp [h,indicator]

end TMEnergyMix
