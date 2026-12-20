import TMFlow
import TMIrrational
/-! Vanishing by a strict decrease of the second moment at essentially
fixed first moment. The list of tested frequencies can change in each round. -/
noncomputable section
namespace TMDescent
open TMGeometry TMFrequency TMDiscard TMFlow Finset Filter Topology
open scoped Classical BigOperators

variable {b : ℕ} (S : TMFlow.System b)
variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem flatten (t n : ℕ) (h : ι → Point) :
    let f := fun x : Path n × ι => row S.s t n x.1 (h x.2)
    (𝔼 x, S.φ (t+n) (f x)) = (𝔼 i, S.φ t (h i)) ∧
    E (S.φ (t+n)) f ≤ E (S.φ t) h := by
  intro f
  constructor
  · rw [prod_mean,expect_comm]
    exact expect_congr rfl (fun i _ => (pull S t n (h i)).symm)
  apply le_trans (S.mix _ f)
  unfold E
  rw [expect_comm]
  apply le_of_eq
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  simp only [f,← row_sub,← Complex.re_expect,← pull]

theorem spread (hb : 2 ≤ b) (hs : TMIrrational.Infinite S.s) (t : ℕ)
    (h : ι → Point) (hn : ∀ i, h i ≠ (0,0)) (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℕ, ∀ m : ℕ, ∃ n : ℕ,
      thin (fun x : Path n × ι => row S.s t n x.1 (h x.2)) δ C (b^m) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (1/δ)
  have hp : (0:ℝ) < H := lt_trans (by positivity) hH
  let L := (univ : Finset ι).toList.map h
  have hn' : ∀ p ∈ L, p ≠ (0,0) := by
    intro p hmem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
    exact hn i
  obtain ⟨C,hC⟩ := frequency b hb (fun j => S.s (t+j)) (tail_infinite _ hs t) L hn' H
  refine ⟨C,?_⟩
  intro m
  obtain ⟨n,hnn⟩ := hC m
  have Hn (i : ι) := hnn (h i) (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  choose g hg hcap using Hn
  refine ⟨n,fun x => g x.2 (List.ofFn x.1),?_,?_⟩
  · rw [prod_mean,expect_comm]
    apply expect_le univ_nonempty
    intro i _
    refine le_trans (le_trans (expect_le_expect ?_) (prob n (fun w => ¬g i w)).le) ?_
    · intro x _
      dsimp only
      by_cases hg : g i (List.ofFn x) <;> simp [hg]
    have hi : (H:ℝ) * TMSelector.count n (fun w => ¬g i w) ≤ (2:ℝ)^n := by
      exact_mod_cast hg i
    apply le_trans _ (show 1/(H:ℝ) ≤ δ from (div_le_iff₀ hp).mpr
      (by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hH).le))
    rw [div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm]
    exact hi
  · intro y
    rw [prod_mean,expect_comm,mul_expect]
    apply expect_le univ_nonempty
    intro i _
    let P := fun w => g i w ∧ TMProject.congr (b^m)
      (act (signs (fun j => S.s (t+j)) n) w (h i)) y
    change ((b^m : ℕ):ℝ)^2 * (𝔼 x : Path n, if P (List.ofFn x) then (1:ℝ) else 0) ≤ C
    refine le_trans (mul_le_mul_of_nonneg_left
      (le_trans (expect_le_expect ?_) (prob n P).le) (sq_nonneg _)) ?_
    · intro x _
      by_cases hx : P (List.ofFn x) <;> simp [hx]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast (show (b^m)^2*TMSelector.count n P ≤ C*2^n from hcap i y)

theorem next (hb : 2 ≤ b) (hs : TMIrrational.Infinite S.s) (t : ℕ)
    (h : ι → Point) (hn : ∀ i, h i ≠ (0,0)) (δ : ℝ) (hd : 0 < δ) (h1 : δ ≤ 1) :
    ∃ (t' : ℕ) (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (f : κ → Point),
      (∀ j, f j ≠ (0,0)) ∧ (𝔼 i, S.φ t' (f i)) = (𝔼 i, S.φ t (h i)) ∧
      E (S.φ t') f ≤ 3/4 * E (S.φ t) h + 20*δ := by
  obtain ⟨C,hC⟩ := spread S hb hs t h hn δ hd
  obtain ⟨B,hB⟩ := S.decay δ hd h1 C
  have hpow : B ≤ b^B := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)
  obtain ⟨n,hf⟩ := hC B
  let g := fun x : Path n × ι => row S.s t n x.1 (h x.2)
  obtain ⟨l,hl,hE⟩ := hB (t+n) B hpow g hf
  let : NeZero l := ⟨by omega⟩
  refine ⟨t+n,Fin l × Path n × ι,inferInstance,inferInstance,
    fun z => dil b (B*z.1.val) (g z.2),?_,?_,?_⟩
  · intro z
    have nz : g z.2 ≠ (0,0) := row_nz _ _ _ _ _ (hn _)
    have hp : b ≠ 0 := by omega
    simpa [dil,TMError.scale,hp,Prod.ext_iff] using nz
  · rw [prod_mean]
    simp only [power,Fintype.expect_const]
    exact (flatten S t n h).1
  · exact hE.trans (by gcongr; exact (flatten S t n h).2)

theorem vanish (hb : 2 ≤ b) (hs : TMIrrational.Infinite S.s)
    (p : Point) (hp : p ≠ (0,0)) : S.φ 0 p = 0 := by
  by_contra hn
  let r := ‖S.φ 0 p‖^2
  have hr : 0 < r := pow_pos (norm_pos_iff.mpr hn) 2
  have hr1 : r ≤ 1 := by
    have H := S.bound 0 (fun _ : Unit => p)
    simpa [r] using H.1.trans H.2
  have descent (n : ℕ) :
      ∃ (t : ℕ) (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (f : κ → Point),
        (∀ j, f j ≠ (0,0)) ∧ (𝔼 i, S.φ t (f i)) = S.φ 0 p ∧
        E (S.φ t) f ≤ 1 - (n:ℝ)*(r/8) := by
    induction n with
    | zero =>
      exact ⟨0,Unit,inferInstance,inferInstance,fun _ => p,fun _ => hp,by simp,
        by simpa using (S.bound 0 (fun _ : Unit => p)).2⟩
    | succ n ih =>
      obtain ⟨t,κ,hκ,hne,h,hh,hm,he⟩ := ih
      have lower : r ≤ E (S.φ t) h := by
        simpa only [hm] using (S.bound t h).1
      obtain ⟨t',ι',hi,hi',f,hf,hf',he'⟩ :=
        next S hb hs t h hh (r/160) (by positivity) (by linarith)
      exact ⟨t',ι',hi,hi',f,hf,hf'.trans hm, by push_cast; linarith⟩
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/(r/8))
  obtain ⟨t,κ,hκ,hne,h,_,_,he⟩ := descent n
  have hpos := (sq_nonneg _).trans (S.bound t h).1
  linarith [(div_lt_iff₀ (by positivity : 0 < r/8)).mp hn']

end TMDescent
