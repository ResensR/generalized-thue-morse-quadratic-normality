import TMEnergy

/-! Uniform collision bounds for the actual finite periodic points.
First fix the spatial resolution. Then take the number of input levels
sufficiently large, uniformly over a compact set of masks. -/
noncomputable section
namespace TMEnergyLimit
open TMSelector TMPhysical TMEnergy TMEnergyCell TMWindows Finset

theorem many (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (M : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K, M ≤ negatives ε k := by
  induction M with
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨N,hN⟩ := TMIrrational.bounded_search K hc hK j
    refine ⟨N+2,?_⟩
    intro k hk ε hε
    obtain ⟨l,hl,hl',he⟩ := hN ε hε
    have hh := hj (l+1) (by omega) ε hε
    have ht := TMChain.negatives_add ε (l+2) (k-(l+2))
    rw [Nat.add_sub_of_le (by omega),negatives,he,ite_eq_left rfl] at ht
    omega

theorem count_le (ε : ℕ → Bool) (k : ℕ) : negatives ε k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [negatives]; split <;> omega

theorem cut (V N n₀ : ℕ) (hv : 64*(V+3) ≤ N) (hn : 2^n₀ ≤ N) :
    ∃ n ≥ n₀, 2*n ≤ N ∧ 2^(V+1)*N ≤ 2^n ∧ 2^n ≤ 2*2^(V+1)*N := by
  have h : ∃ n : ℕ, 2^(V+1)*N ≤ 2^n := ⟨_,Nat.lt_two_pow_self.le⟩
  have ha := Nat.find_spec h
  have hN : N ≤ 2^(V+1)*N := Nat.le_mul_of_pos_left _ (by positivity)
  have hn₀ : n₀ ≤ Nat.find h :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hn.trans (hN.trans ha))
  refine ⟨Nat.find h,hn₀,?_,ha,?_⟩
  · have low : N/4 < 2^(N/4) := Nat.lt_two_pow_self
    have small : 2^(V+1)*N ≤ 2^(N/2) := by
      calc
        _ ≤ 2^(V+1)*(2^2*2^(N/4)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2^((V+1)+(2+N/4)) := by rw [pow_add _ (V+1),pow_add _ 2]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.find_min' h small
    omega
  · have hn' : Nat.find h ≠ 0 := by
      intro z
      rw [z,pow_zero] at ha
      omega
    have low := Nat.find_min h (show Nat.find h-1 < Nat.find h by omega)
    rw [show 2^(Nat.find h) = 2^(Nat.find h-1)*2 by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    rw [mul_assoc 2 (2^(V+1))]
    omega

theorem simplify_bound (A J N P V : ℕ) (hN : 0 < N) (h : A*N ≤ J) :
    J*((A+1)*((16*V+42)*J + A*(6*N)) + A*(J+A))*P^2 ≤
      (A+1)*((16*V+50)*(J*P)^2) := by
  have h₁ : A*(6*N) ≤ 6*J := by rw [mul_left_comm]; omega
  have h₂ : A*(J+A) ≤ (A+1)*(2*J) :=
    Nat.mul_le_mul (by omega) (by have := (Nat.le_mul_of_pos_right A hN).trans h; omega)
  calc
    _ ≤ J*((A+1)*((16*V+42)*J + 6*J) + (A+1)*(2*J))*P^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left h₁ _)) h₂))
    _ = _ := by ring

variable {b : ℕ}

theorem grid_bound (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (V : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K, ∀ d : ℕ, ∀ [NeZero d], 2^(V+4) ≤ d →
      2^(V+1)*grid b ε k d ≤ (16*V+50)*(2^k)^2 := by
  obtain ⟨n₀,hs⟩ := TMEnergy.finite hb K hc hK V (2^(V+1)) (2*2^(V+1))
  obtain ⟨k₀,hm⟩ := many K hc hK (64*(V+3)+2^n₀)
  refine ⟨k₀,?_⟩
  intro k hk ε hε d _ hd
  let N := negatives ε k
  have hcN : 64*(V+3)+2^n₀ ≤ N := hm k hk ε hε
  have hv := (Nat.le_add_right _ _).trans hcN
  have hnn := (Nat.le_add_left _ _).trans hcN
  obtain ⟨n,hn,hnN,hl,hu⟩ := cut V N n₀ hv hnn
  have hNk : N ≤ k := count_le _ _
  have hnK : n+(k-n)=k := Nat.add_sub_of_le (by omega)
  have aux := hs n hn (k-n) N hu hv hnN ε hε (by rw [hnK]) d hd
  rw [hnK, mul_assoc (2^(V+1)+1)] at aux
  have out := aux.trans (simplify_bound (2^(V+1)) (2^n) N (2^(k-n)) V ((by positivity : 0 < 64*(V+3)).trans_le hv) hl)
  rw [← pow_add,hnK] at out
  exact Nat.le_of_mul_le_mul_left out (Nat.succ_pos _)

theorem pair_bound (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (V : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K, ∀ d ≥ 2^(V+4),
      2^(V+1)*pairs b ε k d ≤ 9*(16*V+50)*(2^k)^2 := by
  obtain ⟨k₀,h⟩ := grid_bound hb K hc hK V
  refine ⟨k₀,?_⟩
  intro k hk ε hε d hd
  have : NeZero d := ⟨((by positivity : 0 < 2^(V+4)).trans_le hd).ne'⟩
  apply le_trans (Nat.mul_le_mul_left _ (pairs_le_grid hb ε k d))
  rw [mul_left_comm, mul_assoc 9]
  exact Nat.mul_le_mul_left _ (h k hk ε hε d hd)


theorem near_triangle {m d : ℕ} {p q x : TMKernel.Col} (hp : near m (2*d) p x)
    (hq : near m (2*d) q x) : near m d p q := by
  obtain ⟨e,⟨e₁,e₂⟩,be⟩ := hp
  obtain ⟨f,⟨f₁,f₂⟩,bf⟩ := hq
  refine ⟨TMError.sub e f, ⟨?_,?_⟩,?_⟩
  · have h := Int.dvd_sub e₁ f₁
    simp only [TMError.add,TMError.sub] at h ⊢
    rw [show p.1-q.1+(e.1-f.1)=p.1-x.1+e.1-(q.1-x.1+f.1) by omega]
    exact h
  · have h := Int.dvd_sub e₂ f₂
    simp only [TMError.add,TMError.sub] at h ⊢
    rw [show p.2-q.2+(e.2-f.2)=p.2-x.2+e.2-(q.2-x.2+f.2) by omega]
    exact h
  · apply le_trans (Nat.mul_le_mul_left _ (TMPair.sub_norm e f))
    rw [mul_assoc] at be bf
    rw [mul_add]
    omega

theorem atoms (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε) (T : ℕ) :
    ∃ d₀ k₀ : ℕ, ∀ d ≥ d₀, ∀ k ≥ k₀, ∀ ε ∈ K, ∀ x : TMKernel.Col,
      T * (∑ i ∈ Icc 1 (2^k), indicator (near (modulus b k) d (point b ε k i) x)) ≤ 2^k := by
  let r := 9*50*T^2
  let V := r+r
  let D := 2^(V+4)
  obtain ⟨k₀,h⟩ := pair_bound hb K hc hK V
  refine ⟨2*D,k₀,?_⟩
  intro d hd k hk ε hε x
  let p := fun i => near (modulus b k) d (point b ε k i) x
  let M := ∑ i ∈ Icc 1 (2^k), indicator (p i)
  have m2 : M^2 ≤ pairs b ε k D := by
    unfold M TMEnergy.pairs
    rw [sq,sum_mul]
    apply sum_le_sum
    intro j _
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h₁ : p j
    · by_cases h₂ : p i
      · rw [indicator_of_true h₁,indicator_of_true h₂]
        obtain ⟨u,hu,bu⟩ := h₁
        obtain ⟨v,hv,bv⟩ := h₂
        have hx := near_triangle (m:=modulus b k) (d:=D)
          (p:=point b ε k i) (q:=point b ε k j) (x:=x)
          ⟨v,hv,(Nat.mul_le_mul_right _ hd).trans bv⟩ ⟨u,hu,(Nat.mul_le_mul_right _ hd).trans bu⟩
        simp [indicator,hx]
      · simp [indicator,h₂]
    · simp [indicator,h₁]
  have hV : T^2 * (9*(16*V+50)) ≤ 2^(V+1) := by
    have hpow : r+1 ≤ 2^r := Nat.lt_two_pow_self
    calc
      _ ≤ r*(r+1) := by unfold V r; nlinarith
      _ ≤ 2^r*2^r := Nat.mul_le_mul (by omega) hpow
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold V; omega)
  have hh : (T*M)^2 ≤ (2^k)^2 := by
    rw [mul_pow]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(V+1) by positivity)
    rw [mul_left_comm]
    apply le_trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
      m2).trans (h k hk ε hε D (Nat.le_refl _))))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hV
  change T * M ≤ _
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp hh

end TMEnergyLimit
