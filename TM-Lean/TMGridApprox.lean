import TMHeavyGrid

noncomputable section
namespace TMGridApprox
open TMHeavyGrid TMPlanar Finset
open scoped Classical BigOperators

variable {M R : ℕ}

private theorem coord (hM : 2 ≤ M) (hR : 0 < R) {t k : ℕ} (ht : t < k) (x : ℝ) :
    |(M:ℝ)^t*Int.fract x -
      (M:ℝ)^t*↑⌊(↑(R*M^k):ℝ)*Int.fract x⌋₊/↑(R*M^k)| ≤ 1/(R:ℝ) := by
  have hm : 0 < M := by omega
  have hn : 0 < (↑(R*M^k):ℝ) := by positivity
  have he := Nat.floor_le (show 0 ≤ (↑(R*M^k):ℝ)*Int.fract x from
    mul_nonneg hn.le (Int.fract_nonneg _))
  have he' := Nat.lt_floor_add_one ((↑(R*M^k):ℝ)*Int.fract x)
  have hh : |(↑(R*M^k):ℝ)*Int.fract x - ↑⌊(↑(R*M^k):ℝ)*Int.fract x⌋₊| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith
  have hp : (M:ℝ)^t ≤ (M:ℝ)^k := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ M by omega)) ht.le
  calc
    _ = (M:ℝ)^t * |(↑(R*M^k):ℝ)*Int.fract x - ↑⌊(↑(R*M^k):ℝ)*Int.fract x⌋₊| / ↑(R*M^k) := by
      have eq : (M:ℝ)^t*Int.fract x -
          (M:ℝ)^t*↑⌊(↑(R*M^k):ℝ)*Int.fract x⌋₊/↑(R*M^k) =
          (M:ℝ)^t * ((↑(R*M^k):ℝ)*Int.fract x - ↑⌊(↑(R*M^k):ℝ)*Int.fract x⌋₊) / ↑(R*M^k) := by
        field_simp
      rw [eq,abs_div,abs_mul,abs_of_pos hn,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)^t)]
    _ ≤ (M:ℝ)^k * 1 / ↑(R*M^k) :=
      div_le_div_of_nonneg_right (mul_le_mul hp hh (abs_nonneg _) (by positivity)) hn.le
    _ = _ := by push_cast; field_simp

private theorem dropfloor (M t : ℕ) (x : ℝ) :
    (M:ℝ)^t*x = (M:ℝ)^t*Int.fract x + (((M:ℤ)^t*⌊x⌋:ℤ):ℝ) := by
  push_cast
  rw [← mul_add,Int.fract_add_floor]

theorem approx (hM : 2 ≤ M) (hR : 0 < R) (f : ℝ × ℝ → ℂ)
    (hf : ∀ x y : ℝ, ∀ a b : ℤ, f (x+a,y+b)=f (x,y)) {δ C : ℝ} (hC : 0 < C)
    (hLip : ∀ x y : ℝ × ℝ, ‖f x - f y‖ ≤ C * (|x.1-y.1|+|x.2-y.2|))
    (hR' : 2*C ≤ δ*R) {l : ℕ} (hl : 0 < l) (p : ℝ × ℝ)
    (hp : ¬good f δ M R l (box (R*M^(4*l)) p)) :
    4 * (𝔼 t : Fin (4*l), if 2*δ ≤ ‖f ((M:ℝ)^t.val*p.1,(M:ℝ)^t.val*p.2)‖
        then (1:ℝ) else 0) ≤ 3 := by
  let K := 4*l
  let D := R*M^K
  let q := box D p
  let P := fun t : ℕ => 2*δ ≤ ‖f ((M:ℝ)^t*p.1,(M:ℝ)^t*p.2)‖
  let Q := fun t : ℕ => δ ≤ ‖f ((M:ℝ)^t*q.1/↑D,(M:ℝ)^t*q.2/↑D)‖
  have point (t : ℕ) (ht : t < K) (hp' : P t) : Q t := by
    unfold P at hp'
    rw [dropfloor M t p.1,dropfloor M t p.2,hf] at hp'
    let x := ((M:ℝ)^t*Int.fract p.1,(M:ℝ)^t*Int.fract p.2)
    let y := ((M:ℝ)^t*q.1/↑D,(M:ℝ)^t*q.2/↑D)
    have ha : ‖f x - f y‖ ≤ δ := by
      refine (hLip x y).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (coord hM hR ht p.1) (coord hM hR ht p.2)) hC.le).trans ?_)
      rw [← add_div,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < R)]
      linarith
    change δ ≤ ‖f y‖
    change 2*δ ≤ ‖f x‖ at hp'
    linarith [norm_sub_norm_le (f x) (f y)]
  have hs : ((range K).filter P).card ≤ ((range K).filter Q).card := by
    apply card_le_card
    intro t h
    obtain ⟨ht,hp'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ht,point t (mem_range.mp ht) hp'⟩
  change ¬ 3*l ≤ ((range K).filter Q).card at hp
  have hn : ((range K).filter P).card ≤ 3*l := by omega
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun t => if P t then (1:ℝ) else 0) (4*l),
    sum_boole,← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < ↑(4*l:ℕ))]
  have hn' : 4*((range K).filter P).card ≤ 3*(4*l) := by omega
  exact_mod_cast hn'

theorem box_mem (hM : 2 ≤ M) (hR : 0 < R) (l : ℕ) (p : ℝ × ℝ) :
    box (R*M^(4*l)) p ∈ grid M R (4*l) := by
  have h : 0 < M := by omega
  have bound (x : ℝ) : ⌊(↑(R*M^(4*l)):ℝ)*Int.fract x⌋₊ < R*M^(4*l) :=
    (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg x))).mpr
      (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _))
  exact mem_product.mpr ⟨mem_range.mpr (bound p.1),mem_range.mpr (bound p.2)⟩

end TMGridApprox
