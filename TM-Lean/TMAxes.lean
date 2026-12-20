import TMTower
import TMVaryDecay
import TMVaryCopies

/-! All nonzero axis frequencies vanish, uniformly over compact masks.
Each subsequence is tested along an arbitrary ultrafilter extending atTop. -/
noncomputable section
namespace TMAxes
open TMGeometry TMFourierOrbit Filter Topology TMTower

variable {b : ℕ}

theorem vanish (hb : 2 ≤ b) (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε) (e : ℕ → ℕ → Bool) (he : ∀ i, e i ∈ K)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) (p : Point) (hp : TMDiscard.usable p) :
    Tendsto (fun k => value b (e k) (r k) p) atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  have ht := hr.mono_left hu
  obtain ⟨T⟩ := extract b e r u
  have hv : ∀ t, ∃ (l : Filter ℕ) (f : ℕ → ℕ), l.NeBot ∧ Tendsto f l atTop ∧
      ∀ q, Tendsto (fun k => value b (e k) (f k) q) l (𝓝 (T.φ t q)) :=
    fun t => ⟨u,back r t,inferInstance,later ht t,T.coeff t⟩
  let S : TMFlow.System b := {
    s := T.s
    φ := T.φ
    step := TMTower.step T hb ht
    shift := TMTower.shift T hb ht
    bound := by intro t ι _ _ h; exact TMVaryConv.bounds hb e (back r t) (T.coeff t) h
    mix := by intro t ι κ _ _ _ _ h; exact TMVaryConv.mix hb e (back r t) (T.coeff t) h
    decay := TMVaryDecay.decay hb K hc hi e he T.φ hv (TMTower.shift T hb ht)
  }
  have hz : T.φ 0 p = 0 := by
    by_cases hs : TMIrrational.Infinite S.s
    · have hn : p ≠ (0,0) := by
        have := TMEnd.off hp
        rintro rfl
        exact this rfl
      exact TMDescent.vanish S hb hs p hn
    · refine TMEnd.finite S hs ?_ p hp
      intro t htail q hq
      have cp (j : ℕ) : ∀ᶠ k in (u : Filter ℕ), e k (back r t k - 1 - j) = false := by
        filter_upwards [T.sign (t+j)] with k hk
        rw [show back r t k - 1 - j = back r (t+j+1) k by unfold back; omega,hk]
        exact htail j
      exact tendsto_nhds_unique (T.coeff t q)
        (TMVaryCopies.vanish hb K hc hi e he (back r t) (later ht t) cp q hq)
  simpa only [back,Nat.sub_zero,hz] using T.coeff 0 p

theorem second (h : ℤ) (hh : h ≠ 0) : TMDiscard.usable (0,h) := by
  obtain ⟨a,ha,⟨u,v⟩,hm,he⟩ := TMEnd.axis h hh
  refine ⟨a,ha,(v,u),?_,?_⟩
  · simpa [mixed,add_comm] using hm
  · exact congrArg Prod.swap he

end TMAxes
