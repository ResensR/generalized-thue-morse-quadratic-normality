import TMAllLengths

/-!
# Reversing finite low-side words

A coherent sequence is an arbitrary compatible family of residues;
representatives may be negative and need not be normalized. Reading a
length-l block from the units end in increasing positions has the same
numeric value as the reversed word on the high-to-low reading side.
At most l-1 starting positions are lost, uniformly over all families.
-/
noncomputable section
namespace TMLowRead
open TMAllLengths Finset Filter Topology

def Coherent (b : ℕ) (z : ℕ → ℤ) : Prop :=
  ∀ n m : ℕ, n ≤ m → (b:ℤ)^n ∣ z m-z n

def freq (b : ℕ) (z : ℕ → ℤ) (l w N : ℕ) : ℝ :=
  (∑ j ∈ range N, if (z (j+l) / (b:ℤ)^j) % (b:ℤ)^l = (w:ℤ)
    then (1:ℝ) else 0)/(N:ℝ)

variable {b : ℕ}

theorem coherent_block (hb : 2 ≤ b) (z : ℕ → ℤ) (hz : Coherent b z)
    (j l M : ℕ) (hj : j+l ≤ M) :
    (z M / (b:ℤ)^j) % (b:ℤ)^l = (z (j+l) / (b:ℤ)^j) % (b:ℤ)^l := by
  have hp : (0:ℤ) < b := by omega
  obtain ⟨t,ht⟩ := hz (j+l) M hj
  rw [show z M = z (j+l) + (b:ℤ)^(j+l)*t by omega, pow_add, mul_assoc,
      Int.add_mul_ediv_left _ _ (by positivity),Int.add_mul_emod_self_left]

theorem high_block (hb : 2 ≤ b) (x : ℝ) (i l : ℕ) :
    (TMNormal.block b x i l : ℤ) = ⌊(b:ℝ)^(i+l)*x⌋ % (b:ℤ)^l := by
  let y := (b:ℝ)^i*x
  have he : (b:ℝ)^(i+l)*x = (b:ℝ)^l*Int.fract y + ↑((b:ℤ)^l * ⌊y⌋) := by
    push_cast
    rw [← mul_add,Int.fract_add_floor,pow_add]
    unfold y
    ring
  have hu : (TMNormal.block b x i l:ℤ) < (b:ℤ)^l := by
    exact_mod_cast block_lt b hb x i l
  rw [he,Int.floor_add_intCast,Int.add_mul_emod_self_left,
    ← Int.natCast_floor_eq_floor (mul_nonneg (by positivity) (Int.fract_nonneg _))]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) hu).symm

theorem reverse_block (hb : 2 ≤ b) (z : ℕ → ℤ) (hz : Coherent b z)
    (j l M N : ℕ) (hN : N ≤ M) (hj : j+l ≤ N) :
    (TMNormal.block b ((b:ℝ)^(M-N)*((z M:ℝ)/(b:ℝ)^M)) (N-l-j) l : ℤ) =
      (z (j+l) / (b:ℤ)^j) % (b:ℤ)^l := by
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : (b:ℝ)^(N-l-j+l)*((b:ℝ)^(M-N)*((z M:ℝ)/(b:ℝ)^M)) =
      (z M:ℝ) / ↑(b^j:ℕ) := by
    rw [Nat.cast_pow,← mul_assoc,← pow_add,← mul_div_assoc,
      div_eq_div_iff (by positivity) (by positivity)]
    rw [mul_right_comm,← pow_add,show N-l-j+l+(M-N)+j=M by omega,mul_comm]
  rw [high_block hb,he,Int.floor_div_natCast,Int.floor_intCast,Nat.cast_pow,
    coherent_block hb z hz j l M (by omega)]

private theorem overlap (f g : ℕ → ℝ) (n s : ℕ) (hs : s ≤ n)
    (h : ∀ i < s, f i = g (s-1-i))
    (hfg : ∀ i, |f i - g i| ≤ 1) :
    |(∑ i ∈ range n, f i) - (∑ i ∈ range n, g i)| ≤ ((n-s:ℕ):ℝ) := by
  have he : (∑ i ∈ range s, f i) = ∑ i ∈ range s, g i := by
    rw [← sum_range_reflect g s]
    exact sum_congr rfl (fun i hi => h i (mem_range.mp hi))
  have expand (u : ℕ → ℝ) :
      (∑ i ∈ range n, u i) = (∑ i ∈ range s, u i) + ∑ i ∈ range (n-s), u (s+i) := by
    simpa only [Nat.add_sub_of_le hs] using sum_range_add u s (n-s)
  rw [expand f,expand g,he,add_sub_add_left_eq_sub,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hfg (s+i))).trans_eq
    (by simp))

/-- The loss is at most l-1 hits among N starts. This includes l=0 and N=0. -/
theorem sharp (hb : 2 ≤ b) (z : ℕ → ℤ) (hz : Coherent b z) (l w M N : ℕ) (hN : N ≤ M) :
    |freq b z l w N - TMNormal.freq b ((b:ℝ)^(M-N)*((z M:ℝ)/(b:ℝ)^M)) l w N| ≤
      ((l-1:ℕ):ℝ)/N := by
  let x := (b:ℝ)^(M-N)*((z M:ℝ)/(b:ℝ)^M)
  let f := fun j => if (z (j+l) / (b:ℤ)^j) % (b:ℤ)^l = (w:ℤ) then (1:ℝ) else 0
  let g := TMNormal.hit b x l w
  let s := N-(l-1)
  have h (i : ℕ) (hi : i < s) : f i = g (s-1-i) := by
    unfold f g TMNormal.hit x
    by_cases hl : l = 0
    · subst l
      have hv := block_lt b hb ((b:ℝ)^(M-N)*((z M:ℝ)/(b:ℝ)^M)) (s-1-i) 0
      rw [pow_zero] at hv
      rw [Nat.eq_zero_of_le_zero (by omega : TMNormal.block b
        ((b:ℝ)^(M-N)*((z M:ℝ)/(b:ℝ)^M)) (s-1-i) 0 ≤ 0)]
      simp [eq_comm]
    unfold s at *
    have hj : i+l ≤ N := by omega
    rw [show N-(l-1)-1-i=N-l-i by omega,← reverse_block hb z hz i l M N hN hj]
    simp only [Int.ofNat_inj]
  have hd (i : ℕ) : |f i - g i| ≤ 1 := by
    unfold f g TMNormal.hit
    split_ifs <;> norm_num
  rw [freq,TMNormal.freq,← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (N:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (overlap f g N s (Nat.sub_le _ _) h hd).trans
    (Nat.cast_le.mpr (by unfold s; omega))

theorem compare (hb : 2 ≤ b) (z : ℕ → ℤ) (hz : Coherent b z) (l w M N : ℕ) (hN : N ≤ M) :
    |freq b z l w N - TMNormal.freq b ((b:ℝ)^(M-N)*((z M:ℝ)/(b:ℝ)^M)) l w N| ≤
      2*(l:ℝ)/N := by
  apply (sharp hb z hz l w M N hN).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (by omega : l-1 ≤ 2*l)

theorem difference (hb : 2 ≤ b) (z : ℕ → ℕ → ℤ) (hz : ∀ i, Coherent b (z i))
    (l w : ℕ) (M N : ℕ → ℕ) (hNM : ∀ i, N i ≤ M i) (ht : Tendsto N atTop atTop) :
    Tendsto (fun i => freq b (z i) l w (N i) -
      TMNormal.freq b ((b:ℝ)^(M i-N i)*((z i (M i):ℝ)/(b:ℝ)^M i)) l w (N i))
        atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun i => abs_nonneg _)
    (fun i => sharp hb (z i) (hz i) l w (M i) (N i) (hNM i))
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)

theorem transfer (hb : 2 ≤ b) (z : ℕ → ℕ → ℤ) (hz : ∀ i, Coherent b (z i))
    (l w : ℕ) (M N : ℕ → ℕ) (hNM : ∀ i, N i ≤ M i) (ht : Tendsto N atTop atTop)
    {c : ℝ} (hf : Tendsto (fun i => TMNormal.freq b
      ((b:ℝ)^(M i-N i)*((z i (M i):ℝ)/(b:ℝ)^M i)) l w (N i)) atTop (𝓝 c)) :
    Tendsto (fun i => freq b (z i) l w (N i)) atTop (𝓝 c) := by
  simpa only [sub_add_cancel,zero_add] using (difference hb z hz l w M N hNM ht).add hf

end TMLowRead
