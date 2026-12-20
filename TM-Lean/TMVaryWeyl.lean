import TMWeyl
import TMRealReadout
import TMVaryNormal

/-! Weyl convergence for a sequence of starting points chosen at arbitrary
dyadic scales. The conclusion is uniform in the starting point index. -/
noncomputable section
namespace TMVaryWeyl
open Filter Topology MeasureTheory TMWeyl TMNormal

theorem moving {b : ℕ} (hb : 2 ≤ b) (y : ℕ → ℝ) (r : ℕ → ℕ)
    (hw : ∀ h : ℤ, h ≠ 0 → Tendsto (fun k => TMRealReadout.orbit b (y k) h (r k))
      atTop (𝓝 0)) (l w : ℕ) (hwl : w < b^l) :
    Tendsto (fun k => freq b (y k) l w (2^(r k))) atTop (𝓝 (1/(b:ℝ)^l)) := by
  classical
  let μ := fun k => emp (fun j => (((b:ℝ)^j*y k : ℝ) : T)) (r k)
  have hwk : Tendsto μ atTop (𝓝 haar) := by
    apply weak_of_fourier
    intro h hh
    apply (hw h hh).congr'
    filter_upwards with k
    unfold μ TMRealReadout.orbit
    rw [emp_integral]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [AddCircle.fourier_coe_apply]
    push_cast
    congr 1
    ring
  have hp : 0 < (b:ℝ)^l := by positivity
  let a := (w:ℝ)/(b:ℝ)^l
  let d := ((w:ℝ)+1)/(b:ℝ)^l
  have htop : d ≤ 1 := by
    unfold d
    rw [div_le_one hp]
    exact_mod_cast hwl
  have had : a < d := div_lt_div_of_pos_right (by linarith) hp
  have hm := mass_arc (show 0 ≤ a by unfold a; positivity) htop had
  rw [show d-a = 1/(b:ℝ)^l by unfold a d; rw [← sub_div]; ring] at hm
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hwk (frontier_arc a d)
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (haar : Measure T) (arc a d))).comp h
  rw [hm] at ht
  apply ht.congr'
  filter_upwards with k
  dsimp only [Function.comp_apply,μ]
  rw [emp_mass,freq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold hit
  exact if_congr (block_iff hb (y k) j l w hwl).symm rfl rfl

theorem dyadic {b : ℕ} (hb : 2 ≤ b) (x : ℕ → ℝ)
    (hw : ∀ h : ℤ, h ≠ 0 → ∀ σ r : ℕ → ℕ, Tendsto r atTop atTop →
      Tendsto (fun k => TMRealReadout.orbit b (x (σ k)) h (r k)) atTop (𝓝 0)) :
    TMVaryNormal.Dyadic b x := by
  intro l w hwl δ hd
  rw [eventually_atTop]
  by_contra! hf
  choose r hr σ hσ using hf
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  have hm := moving hb (fun k => x (σ k)) r (fun h hh => hw h hh σ r ht) l w hwl
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp hm δ hd).exists
  rw [Real.dist_eq] at hk
  exact (not_lt_of_ge (hσ k)) hk

end TMVaryWeyl
