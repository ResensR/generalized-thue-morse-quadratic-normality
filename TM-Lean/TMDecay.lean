import TMConv
import TMFlow
import TMSqueeze
import TMIrrational

/-! The empirical contraction passes to any nontrivial limiting filter. -/
noncomputable section
namespace TMDecay
open Finset TMGeometry TMFlow Filter Topology TMFourierOrbit TMGridFourier TMPlanar
open scoped BigOperators

variable {b : ℕ}

theorem power {φ : Point → ℂ} (hh : ∀ p, φ (TMError.scale b p) = φ p)
    (n : ℕ) (p : Point) : φ (dil b n p) = φ p := by
  induction n with
  | zero => simp [dil,TMError.scale]
  | succ n ih =>
    rw [show dil b (n+1) p = TMError.scale b (dil b n p) by
      simp [dil,TMError.scale,pow_succ',mul_assoc],hh,ih]

theorem energy {φ : Point → ℂ} (hh : ∀ p, φ (TMError.scale b p) = φ p)
    {ι : Type} [Fintype ι] (h : ι → Point) (n : ℕ) :
    E φ (fun a => dil b n (h a)) = E φ h := by
  have sub (p q : Point) : dil b n p - dil b n q = dil b n (p-q) := by
    simp [dil,TMError.scale,Prod.sub_def,mul_sub]
  unfold E
  simp only [sub,power hh]

theorem pass (hb : 2 ≤ b) (ε : ℕ → Bool) {l : Filter ℕ} [l.NeBot] {φ : Point → ℂ}
    (hv : ∀ p, Tendsto (fun k => value b ε k p) l (𝓝 (φ p)))
    (hh : ∀ p, φ (TMError.scale b p) = φ p)
    {ι : Type} [Fintype ι] (h : ι → Point) {m L : ℕ} (hL : 0 < L) (δ : ℝ)
    (hc : ∀ᶠ k : ℕ in l,
      (𝔼 i : Fin (2^k), ‖𝔼 t : Fin L, 𝔼 a, wave (dil b (m*t.val) (h a))
        (pt b ε k i.val)‖^2) ≤
      3/4*(𝔼 t : Fin L, 𝔼 i : Fin (2^k), ‖𝔼 a, wave (dil b (m*t.val) (h a))
        (pt b ε k i.val)‖^2) + 20*δ) :
    E φ (fun z : Fin L × ι => dil b (m*z.1.val) (h z.2)) ≤ 3/4 * E φ h + 20*δ := by
  let : NeZero L := ⟨hL.ne'⟩
  let f := fun z : Fin L × ι => dil b (m*z.1.val) (h z.2)
  have ht : Tendsto (fun k => 𝔼 t : Fin L, 𝔼 i : Fin (2^k),
      ‖𝔼 a, wave (dil b (m*t.val) (h a)) (pt b ε k i.val)‖^2) l (𝓝 (E φ h)) := by
    conv_rhs => rw [← Fintype.expect_const (ι:=Fin L) (E φ h)]
    apply TMConv.expect_limit
    intro t
    rw [← energy hh h (m*t.val)]
    exact TMConv.moments hb ε hv (fun a => dil b (m*t.val) (h a))
  refine le_of_tendsto_of_tendsto (TMConv.moments hb ε hv f)
    ((ht.const_mul (3/4)).add_const (20*δ)) ?_
  filter_upwards [hc] with k hk
  simp only [f,prod_mean]
  exact hk

theorem decay (hb : 2 ≤ b) (ε : ℕ → Bool) (hε : TMIrrational.Infinite ε)
    (φ : ℕ → Point → ℂ)
    (hv : ∀ t, ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
      ∀ p, Tendsto (fun k => value b ε k p) l (𝓝 (φ t p)))
    (hh : ∀ t p, φ t (TMError.scale b p) = φ t p) :
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ C : ℕ, ∃ B : ℕ,
    ∀ t m : ℕ, B ≤ b^m → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (h : ι → Point),
      thin h δ C (b^m) → ∃ l : ℕ, 0 < l ∧
      E (φ t) (fun z : Fin l × ι => dil b (m*z.1.val) (h z.2)) ≤ 3/4 * E (φ t) h + 20*δ := by
  intro δ hd h1 C
  obtain ⟨B,hB⟩ := TMSqueeze.decay hb ε hε δ hd h1 C
  refine ⟨B,?_⟩
  intro t m hm ι _ _ h hthin
  obtain ⟨l,hl,hlt,hv'⟩ := hv t
  obtain ⟨L,hL,hc⟩ := hB m hm h hthin
  exact ⟨L,hL,pass hb ε hv' (hh t) h hL δ (hc.filter_mono hlt)⟩

end TMDecay
