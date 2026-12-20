import TMFourierOrbit
import TMGridFourier
import TMPlanar
import TMJensen

/-! Empirical first and second moments. Frequencies may be repeated. -/
noncomputable section
namespace TMConv
open Filter Topology Finset TMPlanar TMGridFourier TMFourierOrbit
open scoped ComplexConjugate BigOperators

variable {b : ℕ} {l : Filter ℕ} {φ : (ℤ × ℤ) → ℂ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem value_wave (b : ℕ) (ε : ℕ → Bool) (k : ℕ) (p : ℤ × ℤ) :
    (𝔼 i : Fin (2^k), wave p (pt b ε k i.val)) = value b ε k p := by
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun j => wave p (pt b ε k j))]
  unfold value TMRealReadout.periodic TMRealReadout.orbit
  apply congrArg (fun z : ℂ => z / ((2^k:ℕ):ℂ))
  apply sum_congr rfl
  intro j _
  apply congrArg TMRealReadout.phase
  simp only [pt,TMRealReadout.ξ]
  push_cast
  ring

theorem wave_sub (p q : ℤ × ℤ) (y : ℝ × ℝ) :
    wave p y * conj (wave q y) = wave (p-q) y := by
  unfold wave TMRealReadout.phase
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp only [Prod.fst_sub,Prod.snd_sub]
  push_cast
  congr 1
  ring

theorem real_expect (f : ι → ℂ) : (𝔼 i, f i).re = 𝔼 i, (f i).re := by
  rw [expect_eq_sum_div_card,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    Complex.re_sum,expect_eq_sum_div_card]

theorem expand (h : ι → ℤ × ℤ) (y : ℝ × ℝ) :
    ‖𝔼 a, wave (h a) y‖^2 = 𝔼 a, 𝔼 c, (wave (h a - h c) y).re := by
  have he : ((‖𝔼 a, wave (h a) y‖^2:ℝ):ℂ) = 𝔼 a, 𝔼 c, wave (h a-h c) y := by
    have hc (f : ι → ℂ) : conj (𝔼 a, f a) = 𝔼 a, conj (f a) := by
      simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hc,Fintype.expect_mul_expect]
    simp_rw [wave_sub]
  simpa only [real_expect,Complex.ofReal_re] using congrArg Complex.re he

theorem expect_limit {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {f : ℕ → ι → 𝕜} {g : ι → 𝕜} (hv : ∀ i, Tendsto (fun k => f k i) l (𝓝 (g i))) :
    Tendsto (fun k => 𝔼 i, f k i) l (𝓝 (𝔼 i, g i)) := by
  simp only [expect_eq_sum_div_card]
  exact (tendsto_finsetSum univ (fun i _ => hv i)).div_const _

theorem first (_hb : 2 ≤ b) (ε : ℕ → Bool)
    (hv : ∀ p, Tendsto (fun k => value b ε k p) l (𝓝 (φ p))) (h : ι → ℤ × ℤ) :
    Tendsto (fun k => 𝔼 i : Fin (2^k), 𝔼 a, wave (h a) (pt b ε k i.val)) l
      (𝓝 (𝔼 a, φ (h a))) := by
  apply Tendsto.congr' _ (expect_limit (f:=fun k a => value b ε k (h a)) (fun i => hv (h i)))
  filter_upwards with k
  rw [expect_comm (univ : Finset (Fin (2^k))) (univ : Finset ι)]
  simp_rw [value_wave]

theorem moments (_hb : 2 ≤ b) (ε : ℕ → Bool)
    (hv : ∀ p, Tendsto (fun k => value b ε k p) l (𝓝 (φ p))) (h : ι → ℤ × ℤ) :
    Tendsto (fun k => 𝔼 i : Fin (2^k), ‖𝔼 a, wave (h a) (pt b ε k i.val)‖^2) l
      (𝓝 (𝔼 a, 𝔼 c, (φ (h a-h c)).re)) := by
  have haux : Tendsto (fun k => 𝔼 a, 𝔼 c, (value b ε k (h a-h c)).re) l
      (𝓝 (𝔼 a, 𝔼 c, (φ (h a-h c)).re)) := by
    apply expect_limit
    intro a
    apply expect_limit
    intro c
    exact (hv _).re
  apply haux.congr'
  filter_upwards with k
  simp_rw [expand]
  rw [expect_comm (univ : Finset (Fin (2^k))) (univ : Finset ι)]
  apply expect_congr rfl
  intro a _
  rw [expect_comm (univ : Finset (Fin (2^k))) (univ : Finset ι)]
  simp_rw [← real_expect,value_wave]

theorem bounds [l.NeBot] [Nonempty ι] (hb : 2 ≤ b) (ε : ℕ → Bool)
    (hv : ∀ p, Tendsto (fun k => value b ε k p) l (𝓝 (φ p))) (h : ι → ℤ × ℤ) :
    ‖𝔼 a, φ (h a)‖^2 ≤ (𝔼 a, 𝔼 c, (φ (h a-h c)).re) ∧
      (𝔼 a, 𝔼 c, (φ (h a-h c)).re) ≤ 1 := by
  have hm := moments hb ε hv h
  constructor
  · exact le_of_tendsto_of_tendsto' ((first hb ε hv h).norm.pow 2) hm (fun k => TMJensen.jensen _)
  · apply le_of_tendsto hm
    filter_upwards with k
    apply expect_le univ_nonempty
    intro i _
    apply le_trans (TMJensen.jensen _)
    apply expect_le univ_nonempty
    intro a _
    simp [wave_norm]

theorem mix [l.NeBot] [Nonempty ι] (hb : 2 ≤ b) (ε : ℕ → Bool)
    (hv : ∀ p, Tendsto (fun k => value b ε k p) l (𝓝 (φ p))) (h : ι × κ → ℤ × ℤ) :
    (𝔼 a, 𝔼 c, (φ (h a-h c)).re) ≤
      𝔼 i : ι, 𝔼 a : κ, 𝔼 c : κ, (φ (h (i,a)-h (i,c))).re := by
  have hh := expect_limit (l:=l)
    (f:=fun k i => 𝔼 j : Fin (2^k), ‖𝔼 a, wave (h (i,a)) (pt b ε k j.val)‖^2)
    (g:=fun i => 𝔼 a, 𝔼 c, (φ (h (i,a)-h (i,c))).re)
    (fun i => moments hb ε hv (fun a => h (i,a)))
  apply le_of_tendsto_of_tendsto' (moments hb ε hv h) hh
  intro k
  rw [expect_comm (univ : Finset ι) (univ : Finset (Fin (2^k)))]
  apply expect_le_expect
  intro j _
  rw [← univ_product_univ,expect_product]
  exact TMJensen.jensen _

end TMConv
