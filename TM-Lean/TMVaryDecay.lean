import TMDecay
import TMVaryConv

/-! Uniform contraction for masks chosen separately at every sample. -/
noncomputable section
namespace TMVaryDecay
open Finset TMGeometry TMFlow Filter Topology TMFourierOrbit TMGridFourier TMPlanar
open TMDecay (energy)
open scoped BigOperators

variable {b : ℕ}

theorem pass (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) {l : Filter ℕ} [l.NeBot] {φ : Point → ℂ}
    (hv : ∀ p, Tendsto (fun k => value b (e k) (r k) p) l (𝓝 (φ p)))
    (hh : ∀ p, φ (TMError.scale b p) = φ p)
    {ι : Type} [Fintype ι] (h : ι → Point) {m L : ℕ} (hL : 0 < L) (δ : ℝ)
    (hc : ∀ᶠ k : ℕ in l,
      (𝔼 i : Fin (2^(r k)), ‖𝔼 t : Fin L, 𝔼 a, wave (dil b (m*t.val) (h a))
        (pt b (e k) (r k) i.val)‖^2) ≤
      3/4*(𝔼 t : Fin L, 𝔼 i : Fin (2^(r k)), ‖𝔼 a, wave (dil b (m*t.val) (h a))
        (pt b (e k) (r k) i.val)‖^2) + 20*δ) :
    E φ (fun z : Fin L × ι => dil b (m*z.1.val) (h z.2)) ≤ 3/4 * E φ h + 20*δ := by
  let : NeZero L := ⟨hL.ne'⟩
  let f := fun z : Fin L × ι => dil b (m*z.1.val) (h z.2)
  have ht : Tendsto (fun k => 𝔼 t : Fin L, 𝔼 i : Fin (2^(r k)),
      ‖𝔼 a, wave (dil b (m*t.val) (h a)) (pt b (e k) (r k) i.val)‖^2) l (𝓝 (E φ h)) := by
    conv_rhs => rw [← Fintype.expect_const (ι:=Fin L) (E φ h)]
    apply TMConv.expect_limit
    intro t
    rw [← energy hh h (m*t.val)]
    exact TMVaryConv.moments hb e r hv (fun a => dil b (m*t.val) (h a))
  refine le_of_tendsto_of_tendsto (TMVaryConv.moments hb e r hv f)
    ((ht.const_mul (3/4)).add_const (20*δ)) ?_
  filter_upwards [hc] with k hk
  simp only [f,prod_mean]
  exact hk

theorem decay (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε) (e : ℕ → ℕ → Bool) (he : ∀ i, e i ∈ K)
    (φ : ℕ → Point → ℂ)
    (hv : ∀ t, ∃ (l : Filter ℕ) (r : ℕ → ℕ), l.NeBot ∧ Tendsto r l atTop ∧
      ∀ p, Tendsto (fun k => value b (e k) (r k) p) l (𝓝 (φ t p)))
    (hh : ∀ t p, φ t (TMError.scale b p) = φ t p) :
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ C : ℕ, ∃ B : ℕ,
    ∀ t m : ℕ, B ≤ b^m → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (h : ι → Point),
      thin h δ C (b^m) → ∃ l : ℕ, 0 < l ∧
      E (φ t) (fun z : Fin l × ι => dil b (m*z.1.val) (h z.2)) ≤ 3/4 * E (φ t) h + 20*δ := by
  intro δ hd h1 C
  obtain ⟨B,hB⟩ := TMSqueeze.uniform hb K hc hi δ hd h1 C
  refine ⟨B,?_⟩
  intro t m hm ι _ _ h hthin
  obtain ⟨l,r,hl,hlt,hv'⟩ := hv t
  obtain ⟨L,hL,hc⟩ := hB m hm h hthin
  exact ⟨L,hL,pass hb e r hv' (hh t) h hL δ (by
    filter_upwards [hlt.eventually hc] with k hk
    exact hk (e k) (he k))⟩

end TMVaryDecay
