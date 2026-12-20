import TMLongCopies

/-!
# Uniform long-copy cancellation

Compactness forces the level of the last complement to tend to infinity
whenever the observed level tends to infinity. The terminal run may itself
grow arbitrarily fast relative to that last complement.
-/
namespace TMVaryCopies
open TMCopies TMFourierOrbit TMLongCopies Filter Topology Finset
variable {b : ℕ}

theorem cut_limit (K : Set (ℕ → Bool)) (hK : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε) (e : ℕ → ℕ → Bool) (hε : ∀ k, e k ∈ K)
    (r : ℕ → ℕ) {l : Filter ℕ} (ht : Tendsto r l atTop) :
    Tendsto (fun k => cut (e k) (r k)) l atTop := by
  apply tendsto_atTop.2
  intro N
  obtain ⟨J,hJ⟩ := TMIrrational.bounded_search K hK hi N
  filter_upwards [ht.eventually (eventually_ge_atTop (J+2))] with k hk
  change J+2 ≤ r k at hk
  obtain ⟨i,hni,hij,hneg⟩ := hJ (e k) (hε k)
  by_contra! h
  have hc := copies (e k) (r k) (i+1) (by omega) (by omega)
  simp [hneg] at hc

theorem gap_limit (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) {l : Filter ℕ}
    (ht : Tendsto r l atTop) (hc : ∀ j : ℕ, ∀ᶠ k in l, e k (r k-1-j) = false) :
    Tendsto (fun k => r k - cut (e k) (r k)) l atTop := by
  apply tendsto_atTop.2
  intro N
  have hcopy : ∀ᶠ k in l, ∀ j ∈ range N, e k (r k-1-j) = false :=
    (eventually_all_finset _).mpr (fun j _ => hc j)
  filter_upwards [ht.eventually (eventually_ge_atTop N),hcopy] with k hk hck
  change N ≤ r k at hk
  by_contra! hn
  have := cut_le (e k) (r k)
  have hz := hck (r k - cut (e k) (r k)) (mem_range.mpr hn)
  rw [show r k-1-(r k-cut (e k) (r k)) = cut (e k) (r k)-1 by omega,
    last (e k) (r k) (by omega)] at hz
  contradiction

theorem of_sparse (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hK : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε) (e : ℕ → ℕ → Bool) (hε : ∀ k, e k ∈ K)
    (r : ℕ → ℕ) {l : Filter ℕ} (ht : Tendsto r l atTop)
    (hc : ∀ j : ℕ, ∀ᶠ k in l, e k (r k-1-j) = false) (p : ℤ × ℤ)
    (hs : ∀ T : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ε ∈ K,
      ε (k-1) = true → T*resonantCount b ε k (p.2-p.1) δ ≤ 2^k) :
    Tendsto (fun k => value b (e k) (r k) p) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ρ hρ
  obtain ⟨T,hT⟩ := exists_nat_gt (1/(ρ/2))
  have hT' : 0 < (T:ℝ) := lt_trans (by positivity) hT
  have hTn : 0 < T := by exact_mod_cast hT'
  have hsmall : 1/(T:ℝ) < ρ/2 := (one_div_lt hT' (by positivity)).mpr hT
  obtain ⟨δ,hδ,k₀,hk₀⟩ := hs T
  have hg : Tendsto (fun k => (2:ℝ)^(r k-cut (e k) (r k))) l atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (gap_limit e r ht hc)
  have hlim : Tendsto (fun k => (2/δ) / (2:ℝ)^(r k-cut (e k) (r k))) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  filter_upwards [(cut_limit K hK hi e hε r ht).eventually (eventually_ge_atTop (k₀+1)),
    hlim.eventually (gt_mem_nhds (by positivity : 0 < ρ/2))] with k hk hg'
  change k₀+1 ≤ cut (e k) (r k) at hk
  have ht' := cut_le (e k) (r k)
  have hcp : ∀ j < r k-cut (e k) (r k), e k (cut (e k) (r k)+j) = false :=
    fun j hj => copies (e k) (r k) _ (by omega) (by omega)
  have hv := finite_bound hb (e k) _ _ hcp p hδ hTn
    (hk₀ _ (by omega) _ (hε k) (last (e k) (r k) (by omega)))
  rw [Nat.add_sub_of_le ht'] at hv
  rw [dist_zero_right]
  exact hv.trans_lt ((add_lt_add hsmall hg').trans_eq (by ring))

theorem vanish (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hK : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε) (e : ℕ → ℕ → Bool) (hε : ∀ k, e k ∈ K)
    (r : ℕ → ℕ) {l : Filter ℕ} (ht : Tendsto r l atTop)
    (hc : ∀ j : ℕ, ∀ᶠ k in l, e k (r k-1-j) = false) (p : ℤ × ℤ) (hp : p.1 ≠ p.2) :
    Tendsto (fun k => value b (e k) (r k) p) l (𝓝 0) :=
  of_sparse hb K hK hi e hε r ht hc p (TMResonance.sparse hb K hK hi (p.2-p.1) (by omega))

end TMVaryCopies
