import TMProject
import TMRealReadout
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Second moment of a masked Fourier average on a translated grid

The mask need not be compatible with the residue classes. We retain the
original normalization, even if no branch survives.
-/
noncomputable section
namespace TMGridFourier
open Finset TMRealReadout
open scoped Classical ComplexConjugate BigOperators

def wave (p : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  phase ((p.1:ℝ)*x.1+(p.2:ℝ)*x.2)

variable {ι : Type*} [Fintype ι] (h : ι → ℤ × ℤ) (good : ι → Prop)

def poly (x : ℝ × ℝ) : ℂ := 𝔼 i, if good i then wave (h i) x else 0

theorem wave_norm (p : ℤ × ℤ) (x : ℝ × ℝ) : ‖wave p x‖ = 1 := phase_norm _

private theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

theorem wave_periodic (p : ℤ × ℤ) (x : ℝ × ℝ) (s t : ℤ) :
    wave p (x.1+s,x.2+t) = wave p x := by
  have e : (p.1:ℝ)*(x.1+s)+(p.2:ℝ)*(x.2+t) =
      (p.1*x.1+p.2*x.2) + ((p.1*s+p.2*t:ℤ):ℝ) := by push_cast; ring
  unfold wave
  dsimp only
  rw [e,phase_add,phase_int,mul_one]

theorem periodic (x : ℝ × ℝ) (s t : ℤ) :
    poly h good (x.1+s,x.2+t) = poly h good x := by
  simp only [poly,wave_periodic]

theorem norm_le [Nonempty ι] (x : ℝ × ℝ) : ‖poly h good x‖ ≤ 1 := by
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply expect_le univ_nonempty
  intro i _
  split <;> simp [wave_norm]

theorem wave_lipschitz (p : ℤ × ℤ) (x y : ℝ × ℝ) :
    ‖wave p x - wave p y‖ ≤ 4*Real.pi*(|(p.1:ℝ)|+|(p.2:ℝ)|)*dist x y := by
  apply le_trans (phase_lipschitz _ _)
  rw [mul_assoc (4*Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (p.1:ℝ)*x.1+p.2*x.2-(p.1*y.1+p.2*y.2) = p.1*(x.1-y.1)+p.2*(x.2-y.2)
      by ring,add_mul]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))

theorem lipschitz [Nonempty ι] :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ × ℝ, ‖poly h good x - poly h good y‖ ≤ L * dist x y := by
  let c (i : ι) := 4*Real.pi*(|((h i).1:ℝ)|+|((h i).2:ℝ)|)
  have hcn (i : ι) : 0 ≤ c i := by unfold c; positivity
  refine ⟨1+∑ i, c i, add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hcn i),?_⟩
  intro x y
  rw [poly,poly,← expect_sub_distrib]
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply expect_le univ_nonempty
  intro i hi
  by_cases ok : good i
  · rw [ite_eq_left ok,ite_eq_left ok]
    apply le_trans (wave_lipschitz _ _ _)
    exact mul_le_mul_of_nonneg_right
      ((single_le_sum (f := c) (fun j _ => hcn j) hi).trans
        (le_add_of_nonneg_left zero_le_one)) dist_nonneg
  · rw [ite_eq_right ok,ite_eq_right ok,sub_self,norm_zero]
    exact mul_nonneg (add_nonneg zero_le_one (sum_nonneg fun j _ => hcn j)) dist_nonneg

private theorem phase_ne {M : ℕ} (hM : 0 < M) (p : ℤ) (hn : ¬(M:ℤ) ∣ p) :
    phase ((p:ℝ)/M) ≠ 1 := by
  intro he
  obtain ⟨n,hn'⟩ := Complex.exp_eq_one_iff.mp he
  have hz : ((p:ℝ)/M:ℝ) = n := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    have hp : (2:ℂ)*Real.pi*Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    apply mul_right_cancel₀ hp
    rw [← hn',Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [div_eq_iff (by positivity : (M:ℝ) ≠ 0),mul_comm] at hz
  exact hn ⟨n, by exact_mod_cast hz⟩

private theorem phase_pow (x : ℝ) (a : ℕ) : phase x ^ a = phase (x*a) := by
  unfold phase
  rw [← Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

private theorem roots {M : ℕ} (hM : 0 < M) (p : ℤ) (hn : ¬(M:ℤ) ∣ p) :
    ∑ a ∈ range M, phase ((p:ℝ)/M)^a = 0 := by
  have hz : phase ((p:ℝ)/M)^M = 1 := by
    rw [phase_pow,div_mul_cancel₀ _ (by positivity),phase_int]
  exact (mul_eq_zero.mp (show (∑ a ∈ range M, phase ((p:ℝ)/M)^a) *
    (phase ((p:ℝ)/M)-1) = 0 by rw [geom_sum_mul,hz,sub_self])).resolve_right
      (sub_ne_zero.mpr (phase_ne hM p hn))

private theorem cross (p t : ℤ × ℤ) (M a b : ℕ) (x : ℝ × ℝ) :
    let y := (((a:ℝ)+x.1)/M,((b:ℝ)+x.2)/M)
    wave p y * conj (wave t y) =
      wave (p-t) (x.1/(M:ℝ),x.2/(M:ℝ)) *
        (phase (((p.1-t.1:ℤ):ℝ)/M)^a * phase (((p.2-t.2:ℤ):ℝ)/M)^b) := by
  dsimp only [wave,Prod.fst_sub,Prod.snd_sub]
  rw [phase_pow,phase_pow,← phase_add,← phase_add]
  unfold phase
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

private theorem ortho {M : ℕ} (hM : 0 < M) (p t : ℤ × ℤ) (x : ℝ × ℝ)
    (hn : ¬ TMProject.congr M p t) :
    ∑ a ∈ range M, ∑ b ∈ range M,
      wave p (((a:ℝ)+x.1)/M,((b:ℝ)+x.2)/M) *
      conj (wave t (((a:ℝ)+x.1)/M,((b:ℝ)+x.2)/M)) = 0 := by
  simp_rw [cross,← Finset.mul_sum]
  rw [← Finset.sum_mul]
  unfold TMProject.congr at hn
  by_cases ha : (M:ℤ) ∣ p.1-t.1
  · rw [roots hM _ (fun hb => hn ⟨ha,hb⟩),mul_zero,mul_zero]
  · rw [roots hM _ ha,zero_mul,mul_zero]

private theorem conj_average (f : ι → ℂ) :
    conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

private def term (i : ι) (x : ℝ × ℝ) : ℂ :=
  if good i then wave (h i) x else 0

private theorem expansion (x : ℝ × ℝ) :
    ((‖poly h good x‖ ^ 2 : ℝ) : ℂ) =
      𝔼 j, 𝔼 i, term h good i x * conj (term h good j x) := by
  change ((‖𝔼 i, term h good i x‖ ^ 2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,conj_average,expect_mul_expect,
    expect_comm]

omit [Fintype ι] in
private theorem part {M : ℕ} (hM : 0 < M) (i j : ι) (x : ℝ × ℝ) :
    ‖∑ a ∈ range M, ∑ b ∈ range M,
      term h good i (((a:ℝ)+x.1)/M,((b:ℝ)+x.2)/M) *
      conj (term h good j (((a:ℝ)+x.1)/M,((b:ℝ)+x.2)/M))‖ ≤
        (M:ℝ)^2 * (if good i ∧ TMProject.congr M (h i) (h j) then (1:ℝ) else 0) := by
  by_cases hi : good i
  · by_cases hj : good j
    · by_cases hc : TMProject.congr M (h i) (h j)
      · simp only [term,hi,hj,hc,↓reduceIte,and_self,mul_one]
        apply le_trans (norm_sum_le _ _)
        apply le_trans (sum_le_sum fun a _ => norm_sum_le _ _)
        simp [wave_norm,sq]
      · simp only [term,hi,hj,hc,↓reduceIte,and_false,mul_zero]
        rw [ortho hM (h i) (h j) x hc,norm_zero]
    · simp [term,hj]
      split <;> positivity
  · simp [term,hi]

/-- Uniform in the translation of the grid. Frequencies need only be
spread out modulo the denominator on the retained part of the path law. -/
theorem grid [Nonempty ι] {M : ℕ} (hM : 0 < M) {C : ℝ} (_hC : 0 ≤ C)
    (cap : ∀ t : ℤ × ℤ, (M:ℝ)^2 *
      (𝔼 i, if good i ∧ TMProject.congr M (h i) t then (1:ℝ) else 0) ≤ C)
    (x : ℝ × ℝ) :
    ∑ a ∈ range M, ∑ b ∈ range M,
      ‖poly h good (((a:ℝ)+x.1)/M,((b:ℝ)+x.2)/M)‖^2 ≤ C := by
  let S := ∑ a ∈ range M, ∑ b ∈ range M,
    ‖poly h good (((a:ℝ)+x.1)/M,((b:ℝ)+x.2)/M)‖^2
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have he : S = ‖(S:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  change S ≤ C
  rw [he]
  unfold S
  simp only [Complex.ofReal_sum,expansion,← expect_sum_comm]
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply expect_le univ_nonempty
  intro j _
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply le_trans _ (cap (h j))
  rw [mul_expect]
  exact expect_le_expect (fun i _ => part h good hM i j x)

theorem lipschitz_sum [Nonempty ι] :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ × ℝ,
      ‖poly h good x - poly h good y‖ ≤ L * (|x.1-y.1|+|x.2-y.2|) := by
  obtain ⟨L,hL,hLip⟩ := lipschitz h good
  refine ⟨L,hL,?_⟩
  intro x y
  apply le_trans (hLip x y)
  apply mul_le_mul_of_nonneg_left _ hL.le
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem discard_error (x : ℝ × ℝ) :
    ‖(𝔼 i, wave (h i) x) - poly h good x‖ ≤
      𝔼 i, if ¬good i then (1:ℝ) else 0 := by
  rw [poly,← expect_sub_distrib]
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  apply expect_le_expect
  intro i _
  by_cases hg : good i <;> simp [hg, wave_norm]

end TMGridFourier
