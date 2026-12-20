import TMEnergyCell

/-! Finite pair bounds for independent positions. No measure or regularity
of cell boundaries is needed. -/
noncomputable section
namespace TMEnergy
open TMSelector TMPhysical TMEnergyMix TMEnergyCell Finset
open scoped Classical

theorem translated {α : Type*} [AddCommGroup α] [Fintype α]
    (n : ℕ) (bin : ℕ → α) (t : α) :
    (∑ j ∈ Icc 1 n, ∑ i ∈ Icc 1 n, indicator (bin i = bin j + t)) ≤ energy n bin := by
  let f := mass n bin
  change (∑ j ∈ Icc 1 n, f (bin j + t)) ≤ _
  rw [← mass_sum n bin (fun x => f (x+t))]
  have heq : (∑ x, f (x+t)^2) = ∑ x, f x ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  rw [mul_sum]
  calc
    _ ≤ ∑ x, (f x ^ 2 + f (x+t) ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      change 2 * (f x * f (x+t)) ≤ _
      nlinarith [sq_nonneg ((f x:ℤ)-f (x+t))]
    _ = _ := by rw [sum_add_distrib,heq,two_mul]; rfl

theorem cover {m d : ℕ} [NeZero d] (hm : 0 < m) (n : ℕ) (z : ℕ → TMKernel.Col) :
    (∑ j ∈ Icc 1 n, ∑ i ∈ Icc 1 n, indicator (near m d (z i) (z j))) ≤
      9 * energy n (fun i => cell m d (z i)) := by
  let bin := fun i => cell m d (z i)
  let H := fun u i j => indicator (bin i = bin j + shift d u)
  calc
    _ ≤ ∑ j ∈ Icc 1 n, ∑ i ∈ Icc 1 n, ∑ u, H u i j := by
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      by_cases h : near m d (z i) (z j)
      · obtain ⟨u,hu⟩ := adjacent hm h
        have hh : bin i = bin j + shift d u := hu
        rw [indicator_of_true h,← indicator_of_true hh]
        exact single_le_sum (f := fun v => H v i j) (fun _ _ => Nat.zero_le _) (mem_univ u)
      · rw [indicator_of_false h]
        exact Nat.zero_le _
    _ = ∑ u, ∑ j ∈ Icc 1 n, ∑ i ∈ Icc 1 n, H u i j := by
      simp_rw [sum_comm (s:=Icc 1 n) (t:=univ)]
    _ ≤ ∑ _u : Fin 3 × Fin 3, energy n bin :=
      sum_le_sum fun u _ => translated n bin (shift d u)
    _ = _ := by simp [bin]

def pairs (b : ℕ) (ε : ℕ → Bool) (k d : ℕ) :=
  ∑ j ∈ Icc 1 (2^k), ∑ i ∈ Icc 1 (2^k),
    indicator (near (modulus b k) d (point b ε k i) (point b ε k j))

def grid (b : ℕ) (ε : ℕ → Bool) (k d : ℕ) [NeZero d] :=
  energy (2^k) (fun i => cell (modulus b k) d (point b ε k i))

theorem mod_pos {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : 0 < modulus b k := by
  have := TMProduct.X_ge hb k
  have := TMConcrete.den_pos (show 2 ≤ TMProduct.X b k by omega)
  unfold modulus
  omega

theorem pairs_le_grid {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (k d : ℕ) [NeZero d] :
    pairs b ε k d ≤ 9 * grid b ε k d :=
  cover (d:=d) (mod_pos hb k) (2^k) (point b ε k)

theorem grid_le_shared {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (n l V d : ℕ) [NeZero d]
    (hd : 2^(V+4) ≤ d) :
    grid b ε (n+l) d ≤
      2^l * ∑ j ∈ Icc 1 (2^n), ∑ i ∈ Icc 1 (2^n), count l (close b ε n l i j V) := by
  unfold grid
  apply energy_shared
  intro i j w h
  obtain ⟨e,he,eh⟩ := same (mod_pos hb (n+l)) h
  exact ⟨e,he,(Nat.mul_le_mul_right _ hd).trans eh⟩

theorem finite {b : ℕ} (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (V U D : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ l N : ℕ, 2^n ≤ D*N → 64*(V+3) ≤ N → 2*n ≤ N →
    ∀ ε ∈ K, TMWindows.negatives ε (n+l) = N →
    ∀ d : ℕ, ∀ [NeZero d], 2^(V+4) ≤ d →
      (U+1)*2^(V+1) * grid b ε (n+l) d ≤
        2^n*((U+1)*((16*V+42)*2^n + 2^(V+1)*(6*N)) + 2^(V+1)*(2^n+U))*(2^l)^2 := by
  obtain ⟨n₀,h⟩ := TMShared.average hb K hc hK V U D
  refine ⟨n₀,?_⟩
  intro n hn l N hJ hv hk ε hε hN d _ hd
  apply le_trans (Nat.mul_le_mul_left _ (grid_le_shared hb ε n l V d hd))
  rw [Nat.mul_left_comm _ (2^l)]
  apply le_trans (Nat.mul_le_mul_left _ (h n hn l N hJ hv hk ε hε hN))
  exact le_of_eq (by ring)

end TMEnergy
