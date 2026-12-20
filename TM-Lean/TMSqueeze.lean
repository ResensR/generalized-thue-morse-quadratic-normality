import TMGridSparse
import TMGridApprox
import TMIrrational
import TMGridFourier
import TMHeavyGrid
import TMFlow
import TMJensen

/-!
# Dilated Fourier averages contract in the empirical second moment

The residue bound controls grid energy. A backward weighted count leaves
few boxes supporting large values for three quarters of all time steps.
The collision estimate removes those boxes, after which a truncated
Cauchy inequality gives contraction.
-/
noncomputable section
namespace TMSqueeze
open TMGridFourier TMPlanar TMFlow Finset Filter
open scoped Classical BigOperators

variable {b m : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
variable (h : ι → ℤ × ℤ) (g : ι → Prop)

def sample (b m : ℕ) (h : ι → ℤ × ℤ) (p : ℝ × ℝ) (t : ℕ) : ℂ :=
  𝔼 a, wave (dil b (m*t) (h a)) p

theorem sample_le (p : ℝ × ℝ) (t : ℕ) : ‖sample b m h p t‖ ≤ 1 := by
  apply le_trans (TMJensen.triangle _)
  apply expect_le univ_nonempty
  intro i _
  exact (wave_norm _ _).le

omit [Nonempty ι] in
theorem sample_scale (p : ℝ × ℝ) (t : ℕ) :
    sample b m h p t =
      𝔼 a, wave (h a) (((↑(b^m:ℕ):ℝ)^t*p.1),((↑(b^m:ℕ):ℝ)^t*p.2)) := by
  apply expect_congr rfl
  intro i _
  unfold wave dil TMError.scale
  dsimp only
  push_cast
  rw [pow_mul]
  congr 1
  ring

omit [Nonempty ι] in
theorem scale_events {δ : ℝ}
    (hd : (𝔼 i, if ¬g i then (1:ℝ) else 0) ≤ δ)
    (p : ℝ × ℝ) (t : ℕ) :
    (if 3*δ ≤ ‖sample b m h p t‖ then (1:ℝ) else 0) ≤
      if 2*δ ≤ ‖poly h g (((↑(b^m:ℕ):ℝ)^t*p.1),((↑(b^m:ℕ):ℝ)^t*p.2))‖ then (1:ℝ) else 0 := by
  let q := (((↑(b^m:ℕ):ℝ)^t*p.1),((↑(b^m:ℕ):ℝ)^t*p.2))
  have step : ‖sample b m h p t - poly h g q‖ ≤ δ := by
    rw [sample_scale]
    exact (discard_error h g q).trans hd
  have le : ‖sample b m h p t‖ ≤ ‖poly h g q‖ + δ :=
    sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans step)
  unfold q at le
  split_ifs <;> norm_num
  linarith

theorem cut (ε : ℕ → Bool) (k l : ℕ) (hl : 0 < l) {δ : ℝ} (hd : 0 < δ)
    (D : Fin (2^k) → Prop) [DecidablePred D]
    (hgood : ∀ i, ¬D i → 4*(𝔼 t : Fin l, if 3*δ ≤ ‖sample b m h (pt b ε k i.val) t.val‖
        then (1:ℝ) else 0) ≤ 3)
    (hbad : (𝔼 i, if D i then (1:ℝ) else 0) ≤ δ) :
    (𝔼 i : Fin (2^k), ‖𝔼 t : Fin l, sample b m h (pt b ε k i.val) t.val‖^2) ≤
      3/4*(𝔼 t : Fin l, 𝔼 i : Fin (2^k), ‖sample b m h (pt b ε k i.val) t.val‖^2) + 20*δ := by
  have : NeZero l := ⟨hl.ne'⟩
  let F := fun (i : Fin (2^k)) (t : Fin l) => sample b m h (pt b ε k i.val) t.val
  have hE := TMJensen.decrease_sharp F D (ε:=3*δ) (by positivity)
    (fun i t => sample_le h _ _) hgood (hbad.trans (by linarith))
  rw [expect_comm (f := fun i t => ‖F i t‖^2)] at hE
  exact hE.trans (add_le_add le_rfl (by linarith))

/-- The threshold B is independent of the frequencies, their number,
their largest norm, and the length of the empirical trajectory. -/
theorem uniform {b : ℕ} (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hK : ∀ ε ∈ K, TMIrrational.Infinite ε)
    (δ : ℝ) (hd : 0 < δ) (_h1 : δ ≤ 1) (C : ℕ) :
    ∃ B : ℕ, ∀ m : ℕ, B ≤ b^m → ∀ {ι : Type} [Fintype ι] [Nonempty ι]
      (h : ι → ℤ × ℤ), thin h δ C (b^m) → ∃ l : ℕ, 0 < l ∧ ∀ᶠ k : ℕ in atTop, ∀ ε ∈ K,
      (𝔼 i : Fin (2^k), ‖𝔼 t : Fin l, 𝔼 a, wave (dil b (m*t.val) (h a))
        (pt b ε k i.val)‖^2) ≤
      3/4*(𝔼 t : Fin l, 𝔼 i : Fin (2^k), ‖𝔼 a, wave (dil b (m*t.val) (h a))
        (pt b ε k i.val)‖^2) + 20*δ := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((C:ℝ)/δ^2)
  have hLC : (C:ℝ) ≤ L*δ^2 := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hL |>.le
  refine ⟨4*(L+1)^4+4,?_⟩
  intro m hm ι _ _ h ht
  obtain ⟨g,loss,cap⟩ := ht
  have hM : 2 ≤ b^m := by omega
  let f := poly h g
  have per : ∀ x y : ℝ, ∀ a c : ℤ, f (x+a,y+c)=f (x,y) :=
    fun x y a c => periodic h g (x,y) a c
  have energy : ∀ x y : ℝ, ∑ i ∈ range (b^m), ∑ j ∈ range (b^m),
      ‖f (((i:ℝ)+x)/↑(b^m:ℕ),((j:ℝ)+y)/↑(b^m:ℕ))‖^2 ≤ L*δ^2 :=
    fun x y => (grid h g (M:=b^m) (C:=(C:ℝ)) (by omega) (by positivity) cap (x,y)).trans hLC
  obtain ⟨A,hA,hLip⟩ := lipschitz_sum h g
  obtain ⟨R,hR⟩ := exists_nat_gt (2*A/δ)
  have hr : 0 < R := by exact_mod_cast (lt_trans (by positivity : 0 < 2*A/δ) hR)
  have hr' : 2*A ≤ δ*R := by rw [mul_comm δ]; exact ((div_lt_iff₀ hd).mp hR).le
  obtain ⟨l₀,h₀⟩ := TMGridSparse.sparse hb K hc hK (b^m) R ((L+1)^4)
    hr hm δ hd
  let l := l₀+1
  have hl : 0 < l := Nat.succ_pos _
  obtain ⟨k₀,hk₀⟩ := h₀ l (Nat.le_succ _)
  let S := (TMHeavyGrid.grid (b^m) R (4*l)).filter (TMHeavyGrid.good f δ (b^m) R l)
  have hs : S.card ≤ R^2*((L+1)^4*(b^m)^2)^l :=
    TMHeavyGrid.heavy hM hr f per hd L energy l
  refine ⟨4*l,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk
  intro ε hε
  let D := fun i : Fin (2^k) => box (R*(b^m)^(4*l)) (pt b ε k i.val) ∈ S
  apply cut h (b:=b) (m:=m) ε k (4*l) (by positivity) hd D _ (hk₀ k hk ε hε S hs)
  intro i hi
  let p := pt b ε k i.val
  have hp : ¬ TMHeavyGrid.good f δ (b^m) R l (box (R*(b^m)^(4*l)) p) := by
    intro hy
    exact hi (mem_filter.mpr ⟨TMGridApprox.box_mem hM hr l p,hy⟩)
  have bound := TMGridApprox.approx hM hr f per hA hLip hr' hl p hp
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply expect_le_expect
  intro t _
  exact scale_events h g loss p t.val


theorem decay {b : ℕ} (hb : 2 ≤ b) (ε : ℕ → Bool) (he : TMIrrational.Infinite ε)
    (δ : ℝ) (hd : 0 < δ) (h1 : δ ≤ 1) (C : ℕ) :
    ∃ B : ℕ, ∀ m : ℕ, B ≤ b^m → ∀ {ι : Type} [Fintype ι] [Nonempty ι]
      (h : ι → ℤ × ℤ), thin h δ C (b^m) → ∃ l : ℕ, 0 < l ∧ ∀ᶠ k : ℕ in atTop,
      (𝔼 i : Fin (2^k), ‖𝔼 t : Fin l, 𝔼 a, wave (dil b (m*t.val) (h a))
        (pt b ε k i.val)‖^2) ≤
      3/4*(𝔼 t : Fin l, 𝔼 i : Fin (2^k), ‖𝔼 a, wave (dil b (m*t.val) (h a))
        (pt b ε k i.val)‖^2) + 20*δ := by
  have hK : ∀ e ∈ ({ε} : Set (ℕ → Bool)), TMIrrational.Infinite e := by simpa using he
  simpa only [Set.mem_singleton_iff,forall_eq] using
    uniform hb {ε} isCompact_singleton hK δ hd h1 C

end TMSqueeze
