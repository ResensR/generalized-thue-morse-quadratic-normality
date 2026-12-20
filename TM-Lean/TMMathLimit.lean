import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Passing a collision estimate to the weak limit (§5.3)

The metric and the finite collection of cells are arbitrary. The strict
pointwise inequality within a cell also works for half-open cells whose
diameter, as a supremum, equals the mesh size. Cell boundaries need not
be continuity sets for the limiting measure.
-/

noncomputable section
namespace TMMathLimit

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
variable {I J K : Type*} [Fintype I]

def tube (δ : ℝ) : Set (X × X) := {z | dist z.1 z.2 < δ}

/-- Probability of strict proximity under two independent samples. -/
def collision (μ : ProbabilityMeasure X) (δ : ℝ) : ℝ :=
  (μ.prod μ).toMeasure.real (tube δ)

/-- Second moment of the masses of a finite family of cells. -/
def energy (μ : ProbabilityMeasure X) (Q : I → Set X) : ℝ :=
  ∑ i, (μ.toMeasure.real (Q i))^2

theorem energy_le_collision (μ : ProbabilityMeasure X) (Q : I → Set X) (δ : ℝ)
    (hm : ∀ i, MeasurableSet (Q i)) (hd : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hs : ∀ i, ∀ x ∈ Q i, ∀ y ∈ Q i, dist x y < δ) :
    energy μ Q ≤ collision μ δ := by
  let f : I → Set (X × X) := fun i => Q i ×ˢ Q i
  have sub : (⋃ i, f i) ⊆ tube δ := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact hs i z.1 hi.1 z.2 hi.2
  have dis : Pairwise fun i j => Disjoint (f i) (f j) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hu hv => disjoint_left.mp (hd hij) hu.1 hv.1
  have h := measureReal_mono (μ := (μ.prod μ).toMeasure) sub
  rw [measureReal_iUnion_fintype dis (fun i => (hm i).prod (hm i))] at h
  simpa only [energy, collision, f, ProbabilityMeasure.toMeasure_prod, measureReal_prod_prod,
    pow_two] using h

section Weak
variable [SecondCountableTopology X] [OpensMeasurableSpace X]
variable {L : Filter J} {μ : ProbabilityMeasure X} {ν : J → ProbabilityMeasure X}

/-- Weak convergence is preserved by forming independent pairs. -/
theorem product_limit (h : Tendsto ν L (𝓝 μ)) :
    Tendsto (fun j => (ν j).prod (ν j)) L (𝓝 (μ.prod μ)) :=
  (ProbabilityMeasure.continuous_prod.tendsto (μ, μ)).comp (h.prodMk_nhds h)

/-- Portmanteau for the open tube around the diagonal. The bound may
vary with the approximation index, for example C plus a vanishing error. -/
theorem collision_limit [L.NeBot] (h : Tendsto ν L (𝓝 μ)) (δ : ℝ)
    {bound : J → ℝ} {C : ℝ} (hc : Tendsto bound L (𝓝 C))
    (hu : ∀ᶠ j in L, collision (ν j) δ ≤ bound j) :
    collision μ δ ≤ C := by
  have op : IsOpen (tube (X := X) δ) := isOpen_lt continuous_dist continuous_const
  have low := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (product_limit h) op
  have hnon : 0 ≤ C := ge_of_tendsto hc (hu.mono fun _ he => measureReal_nonneg.trans he)
  have up : ∀ᶠ j in L, ((ν j).prod (ν j)).toMeasure (tube δ) ≤ ENNReal.ofReal (bound j) := by
    filter_upwards [hu] with j hj
    have q := ENNReal.ofReal_le_ofReal hj
    unfold collision at q
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at q
  have hb : Tendsto (fun j => ENNReal.ofReal (bound j)) L (𝓝 (ENNReal.ofReal C)) :=
    (ENNReal.continuous_ofReal.tendsto C).comp hc
  have hlim := low.trans ((liminf_le_liminf up).trans_eq hb.liminf_eq)
  have realBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim
  rw [ENNReal.toReal_ofReal hnon] at realBound
  exact realBound

/-- First pass to the weak limit, then remove an auxiliary error by a
second limit. The two limiting indices need not be coupled. -/
theorem energy_limit [L.NeBot] {M : Filter K} [M.NeBot] (h : Tendsto ν L (𝓝 μ))
    (Q : I → Set X) (δ : ℝ)
    (hm : ∀ i, MeasurableSet (Q i)) (hd : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hs : ∀ i, ∀ x ∈ Q i, ∀ y ∈ Q i, dist x y < δ)
    {bound : K → J → ℝ} {c : K → ℝ} {C : ℝ}
    (h1 : ∀ k, Tendsto (bound k) L (𝓝 (c k))) (h2 : Tendsto c M (𝓝 C))
    (hu : ∀ k, ∀ᶠ j in L, collision (ν j) δ ≤ bound k j) :
    energy μ Q ≤ C := by
  apply le_trans (energy_le_collision μ Q δ hm hd hs)
  exact ge_of_tendsto h2 (.of_forall fun k => collision_limit h δ (h1 k) (hu k))

end Weak

section Neighbor
variable {A : Type*} [Fintype A]

private theorem perm_dot_le (p : I → ℝ) (e : Equiv.Perm I) :
    (∑ i, p i * p (e i)) ≤ ∑ i, (p i)^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => two_mul_le_add_sq (p i) (p (e i)))
  rw [Finset.sum_add_distrib, Equiv.sum_comp e (fun i => (p i)^2)] at h
  simp_rw [mul_assoc, ← Finset.mul_sum] at h
  rw [← two_mul] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

/-- Each allowed neighbor offset gives a permutation of the cells.
Nine offsets suffice for a two-dimensional periodic square grid. -/
theorem collision_le_energy (μ : ProbabilityMeasure X) (Q : I → Set X)
    (δ : ℝ) (e : A → Equiv.Perm I)
    (cover : ∀ x y : X, dist x y < δ → ∃ a i, x ∈ Q i ∧ y ∈ Q (e a i)) :
    collision μ δ ≤ (Fintype.card A : ℝ) * energy μ Q := by
  let R := fun a i => Q i ×ˢ Q (e a i)
  let π := (μ.prod μ).toMeasure
  have sub : tube δ ⊆ ⋃ a, ⋃ i, R a i := by
    intro z hz
    obtain ⟨a, i, hx, hy⟩ := cover z.1 z.2 hz
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨i, hx, hy⟩⟩
  have one (a : A) : π.real (⋃ i, R a i) ≤ energy μ Q := by
    apply le_trans (measureReal_iUnion_fintype_le _)
    simp only [π, R, ProbabilityMeasure.toMeasure_prod, measureReal_prod_prod]
    exact perm_dot_le (fun i => μ.toMeasure.real (Q i)) (e a)
  apply le_trans (measureReal_mono (μ := π) sub)
  apply le_trans (measureReal_iUnion_fintype_le _)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => one a)

private theorem weighted_sq (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (mass : (∑ a, w a) = 1) :
    (∑ a, w a * f a)^2 ≤ ∑ a, w a * (f a)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (w a)) (fun a => Real.sqrt (w a) * f a)
  simp_rw [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] at h
  simpa only [mass, one_mul] using h

omit [PseudoMetricSpace X] in
/-- Conditioning both samples on the same path increases their
same-cell collision probability. Only mixture identities on cells
are required, not a construction of a measure-valued integral. -/
theorem energy_mixture (μ : ProbabilityMeasure X) (Q : I → Set X)
    (w : A → ℝ) (cond : A → ProbabilityMeasure X)
    (hw : ∀ a, 0 ≤ w a) (mass : (∑ a, w a) = 1)
    (mix : ∀ i, μ.toMeasure.real (Q i) = ∑ a, w a * (cond a).toMeasure.real (Q i)) :
    energy μ Q ≤ ∑ a, w a * energy (cond a) Q := by
  unfold energy
  simp_rw [mix, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a i => w a * ((cond a).toMeasure.real (Q i))^2)]
  exact Finset.sum_le_sum fun i _ =>
    weighted_sq w (fun a => (cond a).toMeasure.real (Q i)) hw mass

/-- An independent-pair collision is bounded by the mean conditional
collision under a shared path, times the number of neighbor offsets. -/
theorem shared_path (μ : ProbabilityMeasure X) (Q : I → Set X)
    (δ : ℝ) {U : Type*} [Fintype U] (e : U → Equiv.Perm I)
    (cover : ∀ x y : X, dist x y < δ → ∃ u i, x ∈ Q i ∧ y ∈ Q (e u i))
    (hm : ∀ i, MeasurableSet (Q i)) (hd : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hs : ∀ i, ∀ x ∈ Q i, ∀ y ∈ Q i, dist x y < δ)
    (w : A → ℝ) (cond : A → ProbabilityMeasure X)
    (hw : ∀ a, 0 ≤ w a) (mass : (∑ a, w a) = 1)
    (mix : ∀ i, μ.toMeasure.real (Q i) = ∑ a, w a * (cond a).toMeasure.real (Q i)) :
    collision μ δ ≤ (Fintype.card U : ℝ) * ∑ a, w a * collision (cond a) δ := by
  apply le_trans (collision_le_energy μ Q δ e cover)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (energy_mixture μ Q w cond hw mass mix)
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (energy_le_collision (cond a) Q δ hm hd hs) (hw a)

end Neighbor

/-- Combined form of the argument in §5.3. The finite path space and its
law may vary with j. Take the weak limit with the auxiliary parameter fixed,
then send that parameter to its own limit. No regularity of cell boundaries
or prescribed convergence rate is needed. -/
theorem energy_of_shared_path_limit
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    {L : Filter J} [L.NeBot] {M : Filter K} [M.NeBot]
    {μ : ProbabilityMeasure X} {ν : J → ProbabilityMeasure X}
    (h : Tendsto ν L (𝓝 μ))
    (Q : I → Set X) (δ : ℝ) {U : Type*} [Fintype U] (e : U → Equiv.Perm I)
    (cover : ∀ x y : X, dist x y < δ → ∃ u i, x ∈ Q i ∧ y ∈ Q (e u i))
    (hm : ∀ i, MeasurableSet (Q i)) (hd : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hs : ∀ i, ∀ x ∈ Q i, ∀ y ∈ Q i, dist x y < δ)
    {A : K → J → Type*} [∀ k j, Fintype (A k j)]
    (w : ∀ k j, A k j → ℝ) (cond : ∀ k j, A k j → ProbabilityMeasure X)
    {bound : K → J → ℝ} {c : K → ℝ} {C : ℝ}
    (h1 : ∀ k, Tendsto (bound k) L (𝓝 (c k))) (h2 : Tendsto c M (𝓝 C))
    (hu : ∀ k, ∀ᶠ j in L,
        (∀ a, 0 ≤ w k j a) ∧ (∑ a, w k j a) = 1 ∧
        (∀ i, (ν j).toMeasure.real (Q i) =
            ∑ a, w k j a * (cond k j a).toMeasure.real (Q i)) ∧
        (∑ a, w k j a * collision (cond k j a) δ) ≤ bound k j) :
    energy μ Q ≤ (Fintype.card U : ℝ) * C := by
  apply energy_limit h Q δ hm hd hs
    (bound := fun k j => (Fintype.card U : ℝ) * bound k j)
    (c := fun k => (Fintype.card U : ℝ) * c k)
    (fun k => tendsto_const_nhds.mul (h1 k)) (tendsto_const_nhds.mul h2)
  intro k
  filter_upwards [hu k] with j hj
  obtain ⟨hw, mass, mix, upper⟩ := hj
  exact le_trans (shared_path (ν j) Q δ e cover hm hd hs (w k j) (cond k j) hw mass mix)
    (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))

end TMMathLimit
