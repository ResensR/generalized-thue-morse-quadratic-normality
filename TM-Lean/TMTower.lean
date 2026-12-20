import TMVaryConv
import TMVaryOrbit
import TMDescent
import TMEnd

/-! A single ultrafilter fixes the signs and every Fourier coefficient
at every finite backward offset. Step and shift equations are derived. -/
noncomputable section
namespace TMTower
open TMGeometry TMFourierOrbit Filter Topology
open scoped BigOperators

theorem selectSign (u : Ultrafilter ℕ) (a : ℕ → Bool) :
    ∃ c : Bool, ∀ᶠ i in (u : Filter ℕ), a i = c := by
  have h : ∀ᶠ i in (u : Filter ℕ), a i = false ∨ a i = true := by
    filter_upwards with i
    cases a i <;> simp
  rcases Ultrafilter.eventually_or.mp h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem selectValue (u : Ultrafilter ℕ) (a : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ c, Tendsto a (u : Filter ℕ) (𝓝 c) := by
  have hp := isCompact_closedBall (0:ℂ) 1
  obtain ⟨c,_,hc⟩ := hp.ultrafilter_le_nhds (u.map a) (by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact Filter.univ_mem' (fun i => by simpa [Metric.mem_closedBall] using ha i))
  rw [Ultrafilter.coe_map] at hc
  exact ⟨c,hc⟩

theorem bounded (b : ℕ) (ε : ℕ → Bool) (k : ℕ) (p : Point) : ‖value b ε k p‖ ≤ 1 := by
  rw [← TMConv.value_wave]
  exact (TMJensen.triangle _).trans (by simp [TMGridFourier.wave_norm])

def back (r : ℕ → ℕ) (t i : ℕ) := r i - t

theorem later {l : Filter ℕ} {r : ℕ → ℕ} (ht : Tendsto r l atTop) (t : ℕ) :
    Tendsto (back r t) l atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [ht.eventually (eventually_ge_atTop (m+t))] with i hi
  unfold back
  omega

structure Trace (b : ℕ) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) (l : Filter ℕ) where
  s : ℕ → Bool
  φ : ℕ → Point → ℂ
  sign : ∀ t, ∀ᶠ k in l, e k (back r (t+1) k) = s t
  coeff : ∀ t p, Tendsto (fun k => value b (e k) (back r t k) p) l (𝓝 (φ t p))

theorem extract (b : ℕ) (e : ℕ → ℕ → Bool) (r : ℕ → ℕ) (u : Ultrafilter ℕ) :
    Nonempty (Trace b e r u) := by
  choose s hs using fun t => selectSign u (fun k => e k (back r (t+1) k))
  choose φ hφ using fun t p => selectValue u
    (fun k => value b (e k) (back r t k) p) (fun k => bounded _ _ _ _)
  exact ⟨⟨s,φ,hs,hφ⟩⟩

variable {b : ℕ} {e : ℕ → ℕ → Bool} {r : ℕ → ℕ} {l : Filter ℕ} [l.NeBot]
variable (T : Trace b e r l) (hb : 2 ≤ b) (ht : Tendsto r l atTop)
include hb ht

theorem shift (t : ℕ) (p : Point) : T.φ t (TMError.scale b p) = T.φ t p := by
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique ((T.coeff t _).sub (T.coeff t p))
    (TMVaryOrbit.shift hb e _ (later ht t) p)

theorem step (t : ℕ) (p : Point) :
    T.φ t p = (T.φ (t+1) (rowStep (T.s t) false p) +
      T.φ (t+1) (rowStep (T.s t) true p))/2 := by
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique_of_eventuallyEq
    ((T.coeff t p).sub (((T.coeff (t+1) _).add (T.coeff (t+1) _)).div_const 2))
    (TMVaryOrbit.step hb e _ (later ht (t+1)) p)
  filter_upwards [T.sign t,ht.eventually (eventually_ge_atTop (t+1))] with k hk hk'
  simp only [hk, show back r (t+1) k+1=back r t k by unfold back; omega]

end TMTower
