import TMAxes
import TMLowBase
import TMReverseWeyl
import TMWindowTransfer

/-! Normality from the units digit upwards. No restriction on factors
shared by the polynomial denominator and the radix. -/
noncomputable section
namespace TMLowMain
open TMProduct TMWindowsNormal TMLowBase Filter Topology

variable {b : ℕ}

theorem approx_error (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ) :
    |approx b ε k - τ b ε| ≤ 2/(X b k:ℝ) := by
  rw [abs_sub_comm]
  apply le_trans (tail_bound hb ε k)
  have h := X_two hb k
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [approx_le_one hb ε k]

/-- Absorb the constant and a linear truncation error into the signed square. -/
theorem correct (hb : 2 ≤ b) (ε : ℕ → Bool) (k : ℕ)
    (A B C D s u z : ℤ) (ha : A ≠ 0) (hs : |s| = 1)
    (h : D*z=A*L b ε k^2+B*s*L b ε k+C+X b k*u) :
    ∃ x : ℝ, |x-(L b ε k:ℝ)^2/(X b k:ℝ)| ≤
       (2*|(B:ℝ)|+|(C:ℝ)|)/(X b k:ℝ) ∧
      (D:ℝ)*((z:ℝ)/(X b k:ℝ)) = A*x + (B*s:ℤ)*τ b ε + u := by
  have hx : (0:ℝ) < X b k := by linarith [X_two hb k]
  have hA : 1 ≤ |(A:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hA' : (A:ℝ) ≠ 0 := by exact_mod_cast ha
  have hs' : |(s:ℝ)| = 1 := by exact_mod_cast hs
  let v : ℝ := (B:ℝ)*s*(approx b ε k-τ b ε) + C/(X b k:ℝ)
  refine ⟨(L b ε k:ℝ)^2/(X b k:ℝ)+v/A,?_,?_⟩
  · rw [add_sub_cancel_left,abs_div]
    apply le_trans (div_le_self (abs_nonneg _) hA)
    unfold v
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,hs',mul_one,abs_div,abs_of_pos hx,add_div,mul_comm 2, mul_div_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (approx_error hb ε k) (abs_nonneg _)) _
  · have hh := congrArg (fun x : ℤ => (x:ℝ)) h
    push_cast at hh ⊢
    unfold v approx
    field_simp
    linear_combination hh

theorem window (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε) (e : ℕ → ℕ → Bool) (he : ∀ i, e i ∈ K)
    (A B C D : ℤ) (ha : A ≠ 0) (z : ℕ → ℕ → ℤ)
    (hz : ∀ i, Image b (e i) A B C D (z i))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) :
    Regular b (fun i => (z i (2^(r i)):ℝ)/(b:ℝ)^(2^(r i))) (fun i => 2^(r i)) := by
  obtain ⟨P,Q,R,S,hP,h⟩ := TMLowForm.reduce hb A B C D ha
  choose s u hs hu using fun i => h (e i) (r i) _ ((hz i).2 (2^(r i)))
  choose x hx heq using fun i =>
    correct hb (e i) (r i) P Q R S (s i) (u i) _ hP (hs i) (hu i)
  have hw := TMReverseWeyl.regular hb e r hr x (C:=2*|(Q:ℝ)|+|(R:ℝ)|)
    (by positivity) hx (fun j hj => TMAxes.vanish hb K hc hi e he r hr _ (TMAxes.second j hj))
  have ht : Tendsto (fun i => (2:ℕ)^(r i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hr
  apply TMWindowTransfer.signed hb e x _ _ ht P Q S u s hs hP _ hw
  intro i
  simpa [X] using heq i

theorem prefixes (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε) (e : ℕ → ℕ → Bool) (he : ∀ i, e i ∈ K)
    (A B C D : ℤ) (ha : A ≠ 0) (z : ℕ → ℕ → ℤ)
    (hz : ∀ i, Image b (e i) A B C D (z i))
    (N : ℕ → ℕ) (hn : Tendsto N atTop atTop) (l w : ℕ) (hw : w < b^l) :
    Tendsto (fun i => TMLowRead.freq b (z i) l w (N i)) atTop (𝓝 (1/(b:ℝ)^l)) := by
  let r := fun i => Nat.log 2 (N i) + 1
  have hN (i : ℕ) : N i ≤ 2^(r i) := (Nat.lt_pow_succ_log_self (by decide) (N i)).le
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [hn.eventually (eventually_ge_atTop (2^m))] with i hi'
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hi'
    unfold r
    omega
  have ht : Tendsto (fun i => (2:ℕ)^(r i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hr
  have hsub : ∀ᶠ i in atTop, N i ≤ 2^(r i) ∧ 2^(r i)/2 ≤ N i := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi'
    refine ⟨hN i,?_⟩
    unfold r
    rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact Nat.pow_log_le_self 2 (by omega)
  have h := window hb K hc hi e he A B C D ha z hz r hr
  exact TMLowRead.transfer hb z (fun i => (hz i).1) l w _ N hN hn
    (suffix hb ht h hsub l w hw)

theorem uniform (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε)
    (A B C D : ℤ) (ha : A ≠ 0) (l w : ℕ) (hw : w < b^l) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∀ ε ∈ K, ∀ z, Image b ε A B C D z →
      |TMLowRead.freq b z l w N - 1/(b:ℝ)^l| < δ := by
  rw [eventually_atTop]
  by_contra! h
  choose N hn e he z hz hbad using h
  have ht : Tendsto N atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hp := prefixes hb K hc hi e he A B C D ha z hz N ht l w hw
  obtain ⟨i,hgood⟩ := (Metric.tendsto_nhds.mp hp δ hd).exists
  rw [Real.dist_eq] at hgood
  exact (hbad i).not_gt hgood

end TMLowMain
