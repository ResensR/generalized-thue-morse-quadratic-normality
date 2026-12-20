import TMNormal
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Analysis.Fourier.AddCircle

/-! Weyl criterion at dyadic lengths, proved via the density of characters,
weak convergence and the boundary of a half-open arc. -/

noncomputable section
namespace TMWeyl
open Filter Topology MeasureTheory Set TMNormal
open scoped ENNReal

def Criterion (b : ℕ) (x : ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 → Tendsto (fun k : ℕ =>
    (∑ j ∈ Finset.range (2^k),
      Complex.exp ((↑(2*Real.pi*((h:ℝ)*((b:ℝ)^j*x))):ℂ) * Complex.I)) /
       ((2^k:ℕ):ℂ)) atTop (𝓝 0)

abbrev T := AddCircle (1 : ℝ)

def haar : ProbabilityMeasure T := ⟨AddCircle.haarAddCircle, inferInstance⟩

def emp (u : ℕ → T) (k : ℕ) : ProbabilityMeasure T :=
  ⟨(((2^k:ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (2^k), Measure.dirac (u j)), by
    constructor
    rw [smul_apply,smul_eq_mul,sum_apply]
    simp [ENNReal.inv_mul_cancel]⟩

theorem emp_integral (u : ℕ → T) (k : ℕ) (f : T → ℂ) :
    (∫ t, f t ∂(emp u k : Measure T)) =
      (∑ j ∈ Finset.range (2^k), f (u j)) / ((2^k:ℕ):ℂ) := by
  change (∫ t, f t ∂(((2^k:ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (2^k), Measure.dirac (u j))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (μ:=fun j => Measure.dirac (u j)) (f:=f) (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]
  rw [mul_comm]

private def avg (μ : ProbabilityMeasure T) (f : C(T,ℂ)) := ∫ t, f t ∂(μ : Measure T)

private theorem integ (μ : ProbabilityMeasure T) (f : C(T,ℂ)) :
    Integrable f (μ : Measure T) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem avg_dist (μ : ProbabilityMeasure T) (f g : C(T,ℂ)) :
    dist (avg μ f) (avg μ g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, avg, avg, ← integral_sub (integ μ f) (integ μ g)]
  simpa using norm_integral_le_of_norm_le_const (μ := (μ : Measure T))
    (f := fun t => f t - g t) (C := ‖f-g‖) (ae_of_all _ (fun t => (f-g).norm_coe_le_norm t))

theorem weak_of_fourier (μ : ℕ → ProbabilityMeasure T)
    (hc : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun k => ∫ t, AddCircle.fourier h t ∂(μ k : Measure T)) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 haar) := by
  let P (f : C(T,ℂ)) := Tendsto (fun k => avg (μ k) f) atTop (𝓝 (avg haar f))
  have poly : ∀ f ∈ Submodule.span ℂ (range (@AddCircle.fourier 1)), P f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨h,rfl⟩ := hf
      by_cases h0 : h = 0
      · subst h
        simp [P,avg]
      · have hh : avg haar (AddCircle.fourier h) = 0 := by
          have he := congrFun (AddCircle.fourierCoeff_fourier (T := 1) h) 0
          simpa [avg, haar, AddCircle.fourierCoeff, Pi.single_eq_of_ne (Ne.symm h0)] using he
        unfold P
        rw [hh]
        exact hc _ h0
    | zero => simp [P, avg]
    | add f g _ _ ihf ihg =>
      have ha (ν : ProbabilityMeasure T) : avg ν (f+g) = avg ν f + avg ν g :=
        integral_add (integ ν f) (integ ν g)
      simp only [P,ha]
      exact Tendsto.add ihf ihg
    | smul a f _ ih =>
      have ha (ν : ProbabilityMeasure T) : avg ν (a • f) = a • avg ν f := by
        simp only [avg, smul_apply, integral_smul]
      simp only [P,ha]
      exact Tendsto.const_smul ih a
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro F
  let f := F.toContinuousMap
  change P f
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hcl : f ∈ closure (↑(Submodule.span ℂ (range (@AddCircle.fourier 1))) : Set C(T,ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hcl (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (poly g hg) (ε/3) (by positivity)] with k hk
  have h₁ := (avg_dist (μ k) f g).trans_lt hfg
  have h₂ := (avg_dist haar f g).trans_lt hfg
  exact lt_of_le_of_lt (dist_triangle4 (avg (μ k) f) (avg (μ k) g) (avg haar g) (avg haar f))
    (by rw [dist_comm (avg haar g)]; linarith)

theorem weak {b : ℕ} (x : ℝ) (hw : Criterion b x) :
    Tendsto (emp (fun j => (((b:ℝ)^j*x : ℝ) : T))) atTop (𝓝 haar) := by
  apply weak_of_fourier
  intro h hh
  apply (hw h hh).congr'
  filter_upwards with k
  rw [emp_integral]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [AddCircle.fourier_coe_apply]
  push_cast
  congr 1
  ring

/-- The quotient image of one half-open interval in the standard cell. -/
def arc (a d : ℝ) : Set T := ((↑) : ℝ → T) '' Ico a d

private theorem open_part (a d : ℝ) :
    IsOpen (((↑) : ℝ → T) '' Ioo a d) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem measurable_arc {a d : ℝ} (had : a < d) : MeasurableSet (arc a d) := by
  have eq : Ico a d = insert a (Ioo a d) := by
    ext x
    simp only [mem_Ico, mem_insert_iff, mem_Ioo]
    constructor
    · intro h
      rcases h.1.eq_or_lt with h'|h'
      · exact Or.inl h'.symm
      · exact Or.inr ⟨h',h.2⟩
    · rintro (rfl|h)
      · exact ⟨le_rfl,had⟩
      · exact ⟨h.1.le,h.2⟩
  rw [arc,eq,image_insert_eq]
  exact (open_part a d).measurableSet.insert _

theorem frontier_arc (a d : ℝ) : (haar : Measure T) (frontier (arc a d)) = 0 := by
  have hs : closure (arc a d) ⊆ ((↑) : ℝ → T) '' Icc a d :=
    closure_minimal (image_mono Ico_subset_Icc_self)
      (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hi : ((↑) : ℝ → T) '' Ioo a d ⊆ interior (arc a d) :=
    interior_maximal (image_mono Ioo_subset_Ico_self) (open_part a d)
  change AddCircle.haarAddCircle (frontier (arc a d)) = 0
  apply measure_mono_null (t := ({(a:T),(d:T)}:Set T)) _
    ((finite_singleton (d:T)).insert (a:T) |>.measure_zero _)
  rintro x ⟨hx,hx'⟩
  obtain ⟨y,hy,rfl⟩ := hs hx
  rcases hy.1.eq_or_lt with rfl|h₁
  · simp
  rcases hy.2.eq_or_lt with rfl|h₂
  · simp
  exact False.elim (hx' (hi ⟨y,⟨h₁,h₂⟩,rfl⟩))

private theorem arc_iff {a d t : ℝ} (ha : 0 ≤ a) (hd : d ≤ 1) (ht : t ∈ Ico 0 (0+1)) :
    (t:T) ∈ arc a d ↔ t ∈ Ico a d := by
  constructor
  · rintro ⟨u,hu,hut⟩
    have hu' : u ∈ Ico (0:ℝ) (0+1) := ⟨ha.trans hu.1, by rw [zero_add]; exact hu.2.trans_le hd⟩
    exact (AddCircle.injOn_coe_Ico (1:ℝ) 0 hu' ht hut) ▸ hu
  · exact fun h => ⟨_,h,rfl⟩

theorem mass_arc {a d : ℝ} (ha : 0 ≤ a) (hd : d ≤ 1) (had : a < d) :
    ((haar : Measure T) (arc a d)).toReal = d-a := by
  have hm : (haar : Measure T) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [haar]
  have he : ((↑) : ℝ → T) ⁻¹' arc a d ∩ Ico (0:ℝ) (0+1) = Ico a d := by
    ext t
    constructor
    · rintro ⟨ht,ht'⟩
      exact (arc_iff ha hd ht').mp ht
    · intro h
      exact ⟨⟨t,h,rfl⟩,ha.trans h.1, by rw [zero_add]; exact h.2.trans_le hd⟩
  have hae : ((↑) : ℝ → T) ⁻¹' arc a d ∩ Ioc (0:ℝ) (0+1) =ᵐ[volume]
      ((↑) : ℝ → T) ⁻¹' arc a d ∩ Ico (0:ℝ) (0+1) := by
    filter_upwards [(Ico_ae_eq_Ioc (μ := volume) (a := (0:ℝ)) (b := 0+1))] with t ht
    exact and_congr_right fun _ => ht.symm
  rw [hm, AddCircle.add_projection_respects_measure 1 0 (measurable_arc had),
    measure_congr hae,
    he, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr had.le)]

theorem emp_mass (u : ℕ → T) (k : ℕ) (s : Set T) [DecidablePred (· ∈ s)] :
    ((emp u k : Measure T) s).toReal =
      (∑ j ∈ Finset.range (2^k), if u j ∈ s then (1:ℝ) else 0) / ((2^k:ℕ):ℝ) := by
  change ((((2^k:ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (2^k), Measure.dirac (u j))
    s).toReal = _
  rw [smul_apply,smul_eq_mul, sum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), div_eq_mul_inv,
    mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : u j ∈ s <;> simp [h, Measure.dirac_apply]

theorem block_iff {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (j l w : ℕ) (hw : w < b^l) :
    block b x j l = w ↔ (((b:ℝ)^j*x : ℝ) : T) ∈
      arc ((w:ℝ)/(b:ℝ)^l) (((w:ℝ)+1)/(b:ℝ)^l) := by
  have hp : 0 < (b:ℝ)^l := by positivity
  have htop : ((w:ℝ)+1)/(b:ℝ)^l ≤ 1 := by
    rw [div_le_one hp]
    exact_mod_cast hw
  let t := (b:ℝ)^j*x
  have ht : Int.fract t ∈ Ico 0 (0+1) := ⟨Int.fract_nonneg t, by simpa using Int.fract_lt_one t⟩
  have hmem := arc_iff (show 0 ≤ (w:ℝ)/(b:ℝ)^l by positivity) htop ht
  rw [AddCircle.coe_fract] at hmem
  rw [hmem,block,Nat.floor_eq_iff (mul_nonneg hp.le (Int.fract_nonneg _)),
    mem_Ico, div_le_iff₀ hp,lt_div_iff₀ hp, mul_comm (Int.fract t)]

theorem dyadic {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (hw : Criterion b x) : Dyadic b x := by
  classical
  intro l w hwl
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
    (weak x hw) (frontier_arc a d)
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (haar : Measure T) (arc a d))).comp h
  rw [hm] at ht
  apply ht.congr'
  filter_upwards with k
  dsimp only [Function.comp_apply]
  rw [emp_mass,freq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold hit
  exact if_congr (block_iff hb x j l w hwl).symm rfl rfl

end TMWeyl
