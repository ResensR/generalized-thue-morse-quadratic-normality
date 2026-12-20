import TMRetain
import TMAlias
import TMProject

/-!
# Frequency diffusion at all scales for arbitrary nonzero input rows

The modulus is B^l and the allowed discarded mass is 1/H. For a fixed
infinite sign stream the retention decision uses a single finite prefix,
independent of l and of the eventual number of steps n. The time needed
by the remainder depends on the modulus but not on the target residue.
The proof uses only finite counts and integer inequalities.
-/
namespace TMFrequency

open TMGeometry TMSelector TMDiscard TMRetain TMDiffusion
open TMContraction (norm)
open TMWindows (negatives)

/-- Prefix of the stream, in row-product order. -/
def signs (s : Nat → Bool) (n : Nat) := (List.range n).map s

theorem signs_length (s : Nat → Bool) (n : Nat) : (signs s n).length = n := by
  simp [signs]

theorem signs_count (s : Nat → Bool) (n : Nat) :
    (signs s n).count true = negatives s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold signs at *
    rw [List.range_succ,List.map_append,List.count_append,ih,negatives]
    cases h : s n <;> simp [h]

theorem signs_add (s : Nat → Bool) (i n : Nat) :
    signs s (i+n) = signs s i ++ signs (fun j => s (i+j)) n := by
  unfold signs
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- An arbitrary threshold of negative letters is crossed and stays crossed. -/
theorem eventual_count (s : Nat → Bool) (hs : ∀ n : Nat, ∃ i ≥ n, s i = true)
    (M : Nat) : ∃ N : Nat, ∀ n ≥ N, M ≤ negatives s n := by
  induction M with
  | zero => exact ⟨0,fun n _ => Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨i,hi,ht⟩ := hs N
    have hat : M+1 ≤ negatives s (i+1) := by
      rw [negatives, ite_eq_left ht]
      exact Nat.succ_le_succ (hN i hi)
    refine ⟨i+1,?_⟩
    intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [TMChain.negatives_add]
    exact Nat.le_trans hat (Nat.le_add_right _ _)

theorem tail_infinite (s : Nat → Bool) (hs : ∀ n : Nat, ∃ i ≥ n, s i = true)
    (a n : Nat) : ∃ i ≥ n, s (a+i) = true := by
  obtain ⟨i,hi,h⟩ := hs (a+n)
  exact ⟨i-a, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩

/-- Bernoulli's inequality, with denominators cleared. -/
theorem power_gain (t : Nat) : (t+3)*3^t ≤ 3*4^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = ((t+1+3)*3)*3^t := by ac_rfl
      _ ≤ ((t+3)*4)*3^t := Nat.mul_le_mul_right _ (by omega)
      _ = (t+3)*3^t*4 := by ac_rfl
      _ ≤ 3*4^t*4 := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

/-- After 6HA negative signs, the exception fraction is at most 1/H for
every nonzero input of norm at most A. Written without division by H. -/
theorem prefix_bound (a b : List Bool) (H A : Nat) (many : 6*(H*A) ≤ a.count true)
    (p : Point) (hp : p ≠ (0,0)) (ha : norm p ≤ A) :
    H * count (a.length+b.length) (fun w => ¬ keep a p w) ≤ 2^(a.length+b.length) := by
  let t := a.count true/2
  have small : H * (3^t * norm p) ≤ 4^t := by
    have mul := Nat.mul_le_mul_left H ha
    have h : 3*(H*norm p) ≤ t+3 := by unfold t; omega
    apply Nat.le_of_mul_le_mul_left (c:=3) _ (by decide)
    apply Nat.le_trans _ (power_gain t)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ h)
  apply Nat.le_of_mul_le_mul_left (c:=4^t) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left H (discarded a b p hp))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ small

/-- From a mixed-row bound modulo 16·B^l to the usable-row bound modulo
B^l. This includes odd B, l = 0, and pure powers of two. -/
theorem suffix_bound (B l : Nat) (hb : 1 ≤ B) (s : Nat → Bool) (n r k : Nat)
    (decomp : B^l = 2^r*(2*k+1))
    (many : rounds (states (2^(r+3)) k) * requirement (r+4) k ≤ negatives s n)
    (v : Point) (hv : usable v) (t : Point) :
    (B^l)^2 * count (signs s n).length
      (fun w => TMProject.congr (B^l) (act (signs s n) w v) t) ≤
      16*B*(norm v)^2*2^(signs s n).length := by
  refine TMAlias.project_scale hv (signs s n) (B^l) B ?_ t
  intro u hu y
  have hq : 2*k+1 ∣ B^l := by rw [decomp]; exact Nat.dvd_mul_left _ _
  have hm : 2*2^(r+3) = 2^(r+4) := Nat.pow_succ'.symm
  have scale : 16*B^l = 2^(r+4)*(2*k+1) := by
    rw [decomp, Nat.pow_add, show (2:Nat)^4 = 16 by decide]
    ac_rfl
  rw [scale, signs_length]
  exact TMProject.mixed_atom s hm (by omega) hb hq many u y hu

/-- Finite version with two explicit negative-letter budgets. No upper
bound on lengths of positive runs is needed in either part. -/
theorem finite_frequency (B l : Nat) (hb : 1 ≤ B) (s : Nat → Bool) (i j r k H A : Nat)
    (decomp : B^l = 2^r*(2*k+1))
    (early : 6*(H*A) ≤ negatives s i)
    (late : rounds (states (2^(r+3)) k) * requirement (r+4) k ≤
      negatives (fun d => s (i+d)) j)
    (p : Point) (hp : p ≠ (0,0)) (ha : norm p ≤ A) :
    H * count (i+j) (fun w => ¬ keep (signs s i) p w) ≤ 2^(i+j) ∧
    ∀ t : Point, (B^l)^2 * count (i+j) (fun w =>
      keep (signs s i) p w ∧ TMProject.congr (B^l) (act (signs s (i+j)) w p) t) ≤
      16*B*(3^i*A)^2 * 2^(i+j) := by
  let a := signs s i
  let b := signs (fun d => s (i+d)) j
  have al : a.length = i := signs_length _ _
  have bl : b.length = j := signs_length _ _
  constructor
  · have hx := prefix_bound a b H A (by unfold a; rw [signs_count]; exact early) p hp ha
    rw [al,bl] at hx
    exact hx
  · intro t
    have h := retained a b p (B^l) B
      (suffix_bound B l hb _ j r k decomp late) t
    rw [al,bl] at h
    rw [signs_add]
    apply Nat.le_trans h
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _))

/-- Uniform all-scale form. The cutoff, and thus even the rule deciding
which paths to retain, can be fixed before choosing the residue scale.
The conclusion applies simultaneously to every nonzero row of norm ≤ A
and every sufficiently long stream prefix, not merely a subsequence. -/
theorem uniform_frequency (B : Nat) (hb : 2 ≤ B)
    (s : Nat → Bool) (hs : ∀ n : Nat, ∃ i ≥ n, s i = true)
    (A H : Nat) :
    ∃ i : Nat, ∀ l : Nat, ∃ N : Nat, ∀ n ≥ N,
    ∀ p : Point, p ≠ (0,0) → norm p ≤ A →
    H * count n (fun w => ¬ keep (signs s i) p w) ≤ 2^n ∧
    ∀ t : Point, (B^l)^2 * count n (fun w =>
      keep (signs s i) p w ∧ TMProject.congr (B^l) (act (signs s n) w p) t) ≤
      16*B*(3^i*A)^2 * 2^n := by
  obtain ⟨i,hi⟩ := eventual_count s hs (6*(H*A))
  refine ⟨i,?_⟩
  intro l
  obtain ⟨r,k,decomp⟩ := TMAlias.split (B^l) (Nat.pow_pos (by omega))
  obtain ⟨J,hJ⟩ := eventual_count (fun d => s (i+d)) (tail_infinite s hs i)
    (rounds (states (2^(r+3)) k) * requirement (r+4) k)
  refine ⟨i+J,?_⟩
  intro n hn p hp ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
  exact finite_frequency B l (by omega) s i j r k H A decomp (hi _ (Nat.le_refl _))
    (hJ _ (by omega)) p hp ha

/-- Section 2, frequency condition 3 in dimension two with zero entropy
loss. The common count denominator is 2^n; H is the reciprocal tolerance.
The same n works for the whole list, and C is fixed before the level l. -/
theorem frequency (B : Nat) (hb : 2 ≤ B) (s : Nat → Bool)
    (hs : ∀ n : Nat, ∃ i ≥ n, s i = true)
    (F : List Point) (hf : ∀ p ∈ F, p ≠ (0,0)) (H : Nat) :
    ∃ C : Nat, ∀ l : Nat, ∃ n : Nat, ∀ p ∈ F,
    ∃ keep : List Bool → Prop,
    H * count n (fun w => ¬ keep w) ≤ 2^n ∧
    ∀ t : Point, (B^l)^2 * count n (fun w =>
      keep w ∧ TMProject.congr (B^l) (act ((List.range n).map s) w p) t) ≤ C*2^n := by
  let A := (F.map norm).sum
  obtain ⟨i,hi⟩ := uniform_frequency B hb s hs A H
  refine ⟨16*B*(3^i*A)^2,?_⟩
  intro l
  obtain ⟨n,hn⟩ := hi l
  refine ⟨n,?_⟩
  intro p hp
  have ha : norm p ≤ A := List.le_sum_of_mem (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact ⟨keep (signs s i) p,hn n (Nat.le_refl _) p (hf p hp) ha⟩

end TMFrequency
