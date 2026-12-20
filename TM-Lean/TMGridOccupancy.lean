import TMPlanar
import TMEnergyLimit

/-! Passage from periodic numerator counts to boxes in the real representatives.
The reversed index is an exact bijection of the two finite populations. -/
noncomputable section
namespace TMGridOccupancy
open Finset TMPlanar TMPhysical TMSelector TMEnergyCell TMEnergy
open scoped Classical BigOperators

theorem real_point {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k i : ℕ) :
    pt b ε k (2^k-i) =
      (((point b ε k i).1:ℝ)/modulus b k, ((point b ε k i).2:ℝ)/modulus b k) := by
  have hh := TMProduct.X_ge hb k
  have hp := TMConcrete.den_pos (show 2 ≤ TMProduct.X b k by omega)
  have hm : (modulus b k:ℝ) = ((TMProduct.X b k:ℝ)-1)^2 := by
    unfold modulus
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
    simp [TMLiftStep.den]
  rw [hm]
  simp only [pt,point,TMLiftStep.z,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_sub,Int.cast_ofNat,Prod.mk.injEq]
  constructor
  · trivial
  · ring

private theorem one_coord {m : ℕ} (hm : 0 < m) (D : ℕ) (x y : ℤ)
    (he : ⌊(D:ℝ)*Int.fract ((x:ℝ)/m)⌋₊ = ⌊(D:ℝ)*Int.fract ((y:ℝ)/m)⌋₊) :
    ∃ e : ℤ, (m:ℤ) ∣ x-y+e ∧ D*e.natAbs ≤ m := by
  let u := (x:ℝ)/m
  let v := (y:ℝ)/m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let e := (m:ℤ)*(⌊u⌋-⌊v⌋) - (x-y)
  refine ⟨e, ⟨⌊u⌋-⌊v⌋,by unfold e; ring⟩,?_⟩
  have hD : 0 ≤ (D:ℝ) := by positivity
  have hu := Nat.floor_le (mul_nonneg hD (Int.fract_nonneg u))
  have hu' := Nat.lt_floor_add_one ((D:ℝ)*Int.fract u)
  change ⌊(D:ℝ)*Int.fract u⌋₊ = ⌊(D:ℝ)*Int.fract v⌋₊ at he
  rw [he] at hu hu'
  have hv := Nat.floor_le (mul_nonneg hD (Int.fract_nonneg v))
  have hv' := Nat.lt_floor_add_one ((D:ℝ)*Int.fract v)
  have hb : |(D:ℝ)*(Int.fract v-Int.fract u)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have heq : (D:ℝ)*e = (D*(Int.fract v-Int.fract u))*(m:ℝ) := by
    unfold e
    push_cast
    unfold Int.fract u v
    field_simp
    ring
  have hr : (D:ℝ)*|↑e| ≤ (m:ℝ) := by
    rw [← abs_of_nonneg hD, ← abs_mul,heq,abs_mul,abs_of_pos hm']
    exact (mul_le_mul_of_nonneg_right hb hm'.le).trans_eq (one_mul _)
  have hi : (D:ℤ)*|e| ≤ (m:ℤ) := by exact_mod_cast hr
  have hh : |(D:ℤ)*e| ≤ (m:ℤ) := by rw [abs_mul,abs_of_nonneg (by omega)]; exact hi
  have := abs_le.mp hh
  have he' : ((D:ℤ)*e).natAbs ≤ m := by omega
  simpa [Int.natAbs_mul] using he'

theorem same_box {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k D i j : ℕ)
    (he : box D (pt b ε k (2^k-i)) = box D (pt b ε k (2^k-j))) :
    near (modulus b k) D (point b ε k i) (point b ε k j) := by
  rw [real_point hb,real_point hb] at he
  obtain ⟨u,hu,bu⟩ := one_coord (mod_pos hb k) D (point b ε k i).1 (point b ε k j).1
    (congrArg Prod.fst he)
  obtain ⟨v,hv,bv⟩ := one_coord (mod_pos hb k) D (point b ε k i).2 (point b ε k j).2
    (congrArg Prod.snd he)
  refine ⟨(u,v),⟨hu,hv⟩,?_⟩
  simp only [TMError.norm]
  rcases le_total u.natAbs v.natAbs with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem rev_eq {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ j : Fin n, f j.val) = ∑ i ∈ Icc 1 n, f (n-i) := by
  rw [Fin.sum_univ_eq_sum_range]
  symm
  apply sum_bij (fun i _ => n-i)
  · intro i hi
    simp only [mem_Icc,mem_range] at hi ⊢
    omega
  · intro i hi j hj hij
    simp only [mem_Icc] at hi hj
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨n-j,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro i _
    rfl

theorem count_bound {α : Type*} (S : Finset α) (s : Finset ℕ) (bin : ℕ → α)
    (E : ℕ → ℕ → Prop) (h : ∀ i j, bin i = bin j → E i j) :
    (∑ i ∈ s, indicator (bin i ∈ S))^2 ≤
      S.card * ∑ j ∈ s, ∑ i ∈ s, indicator (E i j) := by
  let f := fun a => ∑ i ∈ s, indicator (bin i = a)
  have split : (∑ i ∈ s, indicator (bin i ∈ S)) = ∑ a ∈ S, f a := by
    unfold f
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [indicator]
  rw [split]
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℕ)) f
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  apply le_trans cs
  apply Nat.mul_le_mul_left
  have eq : (∑ a ∈ S, f a^2) = ∑ j ∈ s, (if bin j ∈ S then f (bin j) else 0) := by
    simp only [sq]
    conv_lhs =>
      arg 2
      ext a
      lhs
      unfold f
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [indicator]
  rw [eq]
  apply sum_le_sum
  intro j _
  split
  · unfold f
    apply sum_le_sum
    intro i _
    by_cases e : bin i = bin j
    · simp [indicator,e,h _ _ e]
    · simp [indicator,e]
  · exact Nat.zero_le _

def visits (b : ℕ) (ε : ℕ → Bool) (k D : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∑ j : Fin (2^k), indicator (box D (pt b ε k j.val) ∈ S)

theorem visits_bound {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k D : ℕ) (S : Finset (ℕ × ℕ)) :
    (visits b ε k D S)^2 ≤ S.card * TMEnergy.pairs b ε k D := by
  unfold visits
  rw [rev_eq (2^k) (fun j => indicator (box D (pt b ε k j) ∈ S))]
  exact count_bound S _ (fun i => box D (pt b ε k (2^k-i))) _ (same_box hb ε k D)

theorem expect_le {b : ℕ} (ε : ℕ → Bool) (k D T : ℕ) (S : Finset (ℕ × ℕ)) (ht : 0 < T)
    (h : T*visits b ε k D S ≤ 2^k) :
    (𝔼 j : Fin (2^k), if box D (pt b ε k j.val) ∈ S then (1:ℝ) else 0) ≤ 1/(T:ℝ) := by
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  have eq : (∑ j : Fin (2^k), if box D (pt b ε k j.val) ∈ S then (1:ℝ) else 0) =
      (visits b ε k D S : ℝ) := by simp [visits,indicator]
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast h

end TMGridOccupancy
