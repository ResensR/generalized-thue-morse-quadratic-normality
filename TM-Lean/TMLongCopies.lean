import TMFourierOrbit
import TMResonance

/-!
# Vanishing along filters ending with longer and longer copy strings

The cut follows the last complement, so its index also tends to infinity.
The exceptional proportion is controlled before the copy run and the other
columns are bounded by the geometric sum.
-/
namespace TMLongCopies
open TMCopies TMFourierOrbit Filter Topology Finset

def cut (ε : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if ε n then n+1 else cut ε n

theorem cut_le (ε : ℕ → Bool) (n : ℕ) : cut ε n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [cut]; split <;> omega

theorem last (ε : ℕ → Bool) (n : ℕ) (h : 0 < cut ε n) : ε (cut ε n-1) = true := by
  induction n with
  | zero => simp [cut] at h
  | succ n ih =>
    rw [cut] at h ⊢
    split <;> grind

theorem copies (ε : ℕ → Bool) (n i : ℕ) (h : cut ε n ≤ i) (h' : i < n) : ε i = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cut] at h
    by_cases he : i = n
    · subst i
      cases hu : ε n <;> simp [hu] at h ⊢
    · exact ih (by split at h <;> omega) (by omega)

variable {b : ℕ} {l : Filter ℕ}

theorem cut_tendsto (ε : ℕ → Bool) (he : TMIrrational.Infinite ε) (ht : Tendsto id l atTop) :
    Tendsto (cut ε) l atTop := by
  apply tendsto_atTop.2
  intro N
  obtain ⟨i,hi,hei⟩ := he N
  filter_upwards [ht.eventually (eventually_gt_atTop i)] with k hk
  change i < k at hk
  by_contra! h
  have hn := copies ε k i (by omega) hk
  simp [hei] at hn

theorem gap_tendsto (ε : ℕ → Bool) (ht : Tendsto id l atTop)
    (hc : ∀ j : ℕ, ∀ᶠ k in l, ε (k-1-j) = false) :
    Tendsto (fun k => k - cut ε k) l atTop := by
  apply tendsto_atTop.2
  intro N
  have hcopy : ∀ᶠ k in l, ∀ j ∈ range N, ε (k-1-j) = false :=
    (eventually_all_finset _).mpr (fun j _ => hc j)
  filter_upwards [ht.eventually (eventually_ge_atTop N),hcopy] with k hk hck
  change N ≤ k at hk
  by_contra! hn
  have := cut_le ε k
  have hz := hck (k - cut ε k) (mem_range.mpr hn)
  rw [show k-1-(k-cut ε k) = cut ε k-1 by omega, last ε k (by omega)] at hz
  contradiction

theorem finite_bound (hb : 2 ≤ b) (ε : ℕ → Bool) (k g : ℕ)
    (copy : ∀ j < g, ε (k+j) = false) (p : ℤ × ℤ) {δ : ℝ} (hδ : 0 < δ)
    {T : ℕ} (hT : 0 < T) (hs : T*resonantCount b ε k (p.2-p.1) δ ≤ 2^k) :
    ‖value b ε (k+g) p‖ ≤ 1/(T:ℝ) + (2 / δ) / (2:ℝ)^g := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hs' : (T:ℝ)*resonantCount b ε k (p.2-p.1) δ ≤ (2:ℝ)^k := by exact_mod_cast hs
  rw [value_theta hb,norm_div,Complex.norm_natCast]
  apply le_trans (div_le_div_of_nonneg_right (bound hb ε k g copy p.1 p.2 δ hδ) (by positivity))
  push_cast
  rw [pow_add,add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) hT', one_mul]
    convert mul_le_mul_of_nonneg_right hs' (by positivity : (0:ℝ) ≤ 2^g) using 1
    ring
  · exact le_of_eq (by field_simp)

theorem of_sparse (hb : 2 ≤ b) (ε : ℕ → Bool) (he : TMIrrational.Infinite ε)
    (ht : Tendsto id l atTop) (hc : ∀ j : ℕ, ∀ᶠ k in l, ε (k-1-j) = false)
    (p : ℤ × ℤ) (hs : ∀ T : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ε (k-1) = true → T*resonantCount b ε k (p.2-p.1) δ ≤ 2^k) :
    Tendsto (fun k => value b ε k p) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ρ hρ
  obtain ⟨T,hT⟩ := exists_nat_gt (1/(ρ/2))
  have hT' : 0 < (T:ℝ) := lt_trans (by positivity) hT
  have hTn : 0 < T := by exact_mod_cast hT'
  have hsmall : 1/(T:ℝ) < ρ/2 := by
    rw [div_lt_iff₀ hT',mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ρ / 2)).mp hT
  obtain ⟨δ,hδ,k₀,hk₀⟩ := hs T
  have hg : Tendsto (fun k => (2:ℝ)^(k-cut ε k)) l atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (gap_tendsto ε ht hc)
  have hlim : Tendsto (fun k => (2/δ) / (2:ℝ)^(k-cut ε k)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  filter_upwards [(cut_tendsto ε he ht).eventually (eventually_ge_atTop (k₀+1)),
    hlim.eventually (gt_mem_nhds (by positivity : 0 < ρ/2))] with k hk hg'
  change k₀+1 ≤ cut ε k at hk
  have ht' := cut_le ε k
  have hcp : ∀ j < k-cut ε k, ε (cut ε k+j) = false :=
    fun j hj => copies ε k _ (by omega) (by omega)
  have hv := finite_bound hb ε (cut ε k) (k-cut ε k) hcp p hδ hTn
    (hk₀ _ (by omega) (last ε k (by omega)))
  rw [Nat.add_sub_of_le ht'] at hv
  rw [dist_zero_right]
  exact hv.trans_lt ((add_lt_add hsmall hg').trans_eq (by ring))

theorem vanish (hb : 2 ≤ b) (ε : ℕ → Bool) (he : TMIrrational.Infinite ε)
    {l : Filter ℕ} (ht : Tendsto id l atTop)
    (hc : ∀ j : ℕ, ∀ᶠ k in l, ε (k-1-j) = false)
    (p : ℤ × ℤ) (hp : p.1 ≠ p.2) :
    Tendsto (fun k => value b ε k p) l (𝓝 0) := by
  apply of_sparse hb ε he ht hc p
  intro T
  obtain ⟨δ,hδ,k₀,hk₀⟩ := TMResonance.sparse hb {ε} isCompact_singleton
    (by simpa using he) (p.2-p.1) (by omega) T
  exact ⟨δ,hδ,k₀,fun k hk => hk₀ k hk ε (by simp)⟩

end TMLongCopies
