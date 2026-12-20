import TMFiniteRule

/-!
# The closure obstruction to uniform normality

For every fixed sample size the word of value one still fails in a
neighbourhood of the rational specialization. This is enough for a
contradiction even though indicator frequencies need not be continuous.
-/

namespace TMNecessity
open TMProduct TMNormal Filter Topology

variable {b : ℕ}

/-- A small perturbation of a rational orbit cannot land in the second
cell. There is no assumption on the sign of the rational number. -/
theorem absent (b : ℕ) (q : ℚ) (l : ℕ) (hl : 3*q.den < b^l)
    (j : ℕ) (x : ℝ) (hx : |(b:ℝ)^l * ((b:ℝ)^j * x - (b:ℝ)^j * (q:ℝ))| < 1) :
    block b x j l ≠ 1 := by
  let y := (b:ℝ)^j*x
  let z := (b:ℝ)^j*(q:ℝ) - (⌊y⌋:ℝ)
  let m := (b:ℤ)^j * q.num - ⌊y⌋ * (q.den:ℤ)
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have hm : (m:ℝ) = z * (q.den:ℝ) := by
    unfold m z
    push_cast
    rw [Rat.cast_def q]
    field_simp
  have hs : (3:ℝ)*q.den < (b:ℝ)^l := by exact_mod_cast hl
  intro h
  change ⌊(b:ℝ)^l * Int.fract y⌋₊ = 1 at h
  have hlo : (1:ℝ) ≤ (b:ℝ)^l * Int.fract y := by
    simpa [h] using Nat.floor_le (show 0 ≤ (b:ℝ)^l * Int.fract y from
      mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hhi : (b:ℝ)^l * Int.fract y < 2 := by
    simpa [h,one_add_one_eq_two] using Nat.lt_floor_add_one ((b:ℝ)^l * Int.fract y)
  rw [show (b:ℝ)^j*x - (b:ℝ)^j*(q:ℝ) = Int.fract y - z by unfold z; rw [Int.fract]; unfold y; ring,
      mul_sub, abs_lt] at hx
  have hp : 0 < (b:ℝ)^l * z := by linarith
  have hu : (b:ℝ)^l * z < 3 := by linarith
  have hlt : 0 < z := pos_of_mul_pos_right hp (by positivity)
  have hp : (0:ℝ) < m := hm.symm ▸ mul_pos hlt hd
  have hp' : 1 ≤ m := Int.add_one_le_of_lt (by exact_mod_cast hp : 0 < m)
  have h1 : (1:ℝ) ≤ z * q.den := by rw [← hm]; exact_mod_cast hp'
  linarith [mul_lt_mul_of_pos_right hs hlt]

theorem absent_open (b : ℕ) (q : ℚ) (l : ℕ) (hl : 3*q.den < b^l) (N : ℕ) :
    ∀ᶠ x in 𝓝 (q:ℝ), freq b x l 1 N = 0 := by
  have h : ∀ᶠ x in 𝓝 (q:ℝ), ∀ j ∈ Finset.range N, block b x j l ≠ 1 := by
    rw [eventually_all_finset]
    intro j _
    let f : ℝ → ℝ := fun x => |(b:ℝ)^l * ((b:ℝ)^j * x - (b:ℝ)^j * (q:ℝ))|
    have hc : Continuous f := by unfold f; fun_prop
    have h0 : f q < 1 := by simp [f]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with x hx
    exact absent b q l hl j x hx
  filter_upwards [h] with x hx
  unfold freq
  rw [Finset.sum_eq_zero (fun j hj => by simp [hit,hx j hj]), zero_div]

theorem continuous_c (hb : 2 ≤ b) : Continuous (TMSeries.c b) := by
  have eq : TMSeries.c b = fun ε => (1/((b:ℝ)-1) - τ b ε)/2 := by
    funext ε
    rw [TMSeries.τ_eq_c hb]
    ring
  rw [eq]
  exact (continuous_const.sub (TMSeries.continuous_τ hb)).div_const _

theorem continuous_quad (hb : 2 ≤ b) (a d e : ℚ) :
    Continuous (fun ε => quad a d e (TMSeries.c b ε)) := by
  have hc := continuous_c hb
  unfold quad
  fun_prop

/-- The topological obstruction already follows from a uniform positive
lower bound for the frequency of the single word of value one. -/
theorem necessary (hb : 2 ≤ b) (E : Set (ℕ → Bool)) (a d e : ℚ)
    (hE : ∀ l : ℕ, 1 < b^l → ∃ N : ℕ, ∀ ε ∈ E, 0 < freq b (quad a d e (TMSeries.c b ε)) l 1 N) :
    ∀ ε ∈ closure E, TMIrrational.Infinite ε := by
  intro ε hε
  by_contra hf
  obtain ⟨r,hr⟩ := TMFiniteRule.rational hb ε hf
  let q := a*r^2+d*r+e
  have eq : quad a d e (TMSeries.c b ε) = (q:ℝ) := by
    rw [hr]
    unfold quad q
    push_cast
    rfl
  let l := 3*q.den
  have hl : 3*q.den < b^l := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  obtain ⟨N,hN⟩ := hE l (by have := q.den_pos; omega)
  have hc : Tendsto (fun η => quad a d e (TMSeries.c b η)) (𝓝 ε) (𝓝 (q:ℝ)) := by
    rw [← eq]
    exact (continuous_quad hb a d e).continuousAt
  have hz := hc.eventually (absent_open b q l hl N)
  obtain ⟨η,hη,hm⟩ := ((mem_closure_iff_frequently.mp hε).and_eventually hz).exists
  exact (hN η hη).ne hm.symm

theorem uniform_necessary (hb : 2 ≤ b) (E : Set (ℕ → Bool)) (a d e : ℚ)
    (hE : ∀ l w : ℕ, w < b^l → ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop,
       ∀ ε ∈ E, |freq b (quad a d e (TMSeries.c b ε)) l w N - 1/(b:ℝ)^l| < δ) :
    ∀ ε ∈ closure E, TMIrrational.Infinite ε := by
  apply necessary hb E a d e
  intro l hl
  have hp : 0 < b := by omega
  obtain ⟨N,hN⟩ := (hE l 1 hl (1/(b:ℝ)^l) (by positivity)).exists
  refine ⟨N,?_⟩
  intro ε hε
  linarith [(abs_lt.mp (hN ε hε)).1]

end TMNecessity
