import TMConv

/-! Fourier moments without a fixed mask or prescribed sampling schedule. -/
noncomputable section
namespace TMVaryConv
open Filter Topology Finset TMPlanar TMGridFourier TMFourierOrbit
open TMConv (value_wave real_expect expand expect_limit)
open scoped BigOperators

variable {b : ℕ} {l : Filter ℕ} {φ : (ℤ × ℤ) → ℂ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem first (_hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ)
    (hv : ∀ p, Tendsto (fun k => value b (e k) (r k) p) l (𝓝 (φ p))) (h : ι → ℤ × ℤ) :
    Tendsto (fun k => 𝔼 i : Fin (2^(r k)), 𝔼 a, wave (h a) (pt b (e k) (r k) i.val)) l
      (𝓝 (𝔼 a, φ (h a))) := by
  apply Tendsto.congr' _ (expect_limit (f:=fun k a => value b (e k) (r k) (h a)) (fun i => hv (h i)))
  filter_upwards with k
  rw [expect_comm (univ : Finset (Fin (2^(r k)))) (univ : Finset ι)]
  simp_rw [value_wave]

theorem moments (_hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ)
    (hv : ∀ p, Tendsto (fun k => value b (e k) (r k) p) l (𝓝 (φ p))) (h : ι → ℤ × ℤ) :
    Tendsto (fun k => 𝔼 i : Fin (2^(r k)), ‖𝔼 a, wave (h a) (pt b (e k) (r k) i.val)‖^2) l
      (𝓝 (𝔼 a, 𝔼 c, (φ (h a-h c)).re)) := by
  have haux : Tendsto (fun k => 𝔼 a, 𝔼 c, (value b (e k) (r k) (h a-h c)).re) l
      (𝓝 (𝔼 a, 𝔼 c, (φ (h a-h c)).re)) := by
    apply expect_limit
    intro a
    apply expect_limit
    intro c
    exact (hv _).re
  apply haux.congr'
  filter_upwards with k
  simp_rw [expand]
  rw [expect_comm (univ : Finset (Fin (2^(r k)))) (univ : Finset ι)]
  apply expect_congr rfl
  intro a _
  rw [expect_comm (univ : Finset (Fin (2^(r k)))) (univ : Finset ι)]
  simp_rw [← real_expect,value_wave]

theorem bounds [l.NeBot] [Nonempty ι] (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ)
    (hv : ∀ p, Tendsto (fun k => value b (e k) (r k) p) l (𝓝 (φ p))) (h : ι → ℤ × ℤ) :
    ‖𝔼 a, φ (h a)‖^2 ≤ (𝔼 a, 𝔼 c, (φ (h a-h c)).re) ∧
      (𝔼 a, 𝔼 c, (φ (h a-h c)).re) ≤ 1 := by
  have hm := moments hb e r hv h
  constructor
  · exact le_of_tendsto_of_tendsto' ((first hb e r hv h).norm.pow 2) hm (fun k => TMJensen.jensen _)
  · apply le_of_tendsto hm
    filter_upwards with k
    apply expect_le univ_nonempty
    intro i _
    apply le_trans (TMJensen.jensen _)
    apply expect_le univ_nonempty
    intro a _
    simp [wave_norm]

theorem mix [l.NeBot] [Nonempty ι] (hb : 2 ≤ b) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ)
    (hv : ∀ p, Tendsto (fun k => value b (e k) (r k) p) l (𝓝 (φ p))) (h : ι × κ → ℤ × ℤ) :
    (𝔼 a, 𝔼 c, (φ (h a-h c)).re) ≤
      𝔼 i : ι, 𝔼 a : κ, 𝔼 c : κ, (φ (h (i,a)-h (i,c))).re := by
  have hh := expect_limit (l:=l)
    (f:=fun k i => 𝔼 j : Fin (2^(r k)), ‖𝔼 a, wave (h (i,a)) (pt b (e k) (r k) j.val)‖^2)
    (g:=fun i => 𝔼 a, 𝔼 c, (φ (h (i,a)-h (i,c))).re)
    (fun i => moments hb e r hv (fun a => h (i,a)))
  apply le_of_tendsto_of_tendsto' (moments hb e r hv h) hh
  intro k
  rw [expect_comm (univ : Finset ι) (univ : Finset (Fin (2^(r k))))]
  apply expect_le_expect
  intro j _
  rw [← univ_product_univ,expect_product]
  exact TMJensen.jensen _

end TMVaryConv
