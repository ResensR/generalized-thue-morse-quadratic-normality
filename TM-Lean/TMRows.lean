import TMDouble
import TMReach

/-!
# From integer lifts to the network count (§4.3)

The odd factor enters the cardinality calculation only through its cardinality.
No formula for the number of special linear matrices is required here.
-/
namespace TMRows

open TMGeometry
variable {m e k : Nat}

/-- Reduction of an integer row has mixed parity exactly when its sum is odd. -/
theorem parity_iff (m : Nat) (p : Point) :
    TMDouble.parity m ((p.1 : ZMod (2*m)) + (p.2 : ZMod (2*m))) = 1 ↔ mixed p := by
  rw [← Int.cast_add, map_intCast, ← Int.cast_one (R := ZMod 2),
    ZMod.intCast_eq_intCast_iff]
  change (p.1+p.2) % 2 = (1 : Int) % 2 ↔ _
  rfl

/-- Pick ordinary nonnegative integer representatives of a finite mixed row. -/
theorem lift_row [NeZero m] (x : TMDouble.Row m) :
    ∃ p : Point, mixed p ∧
      x.val = ((p.1 : ZMod (2*m)), (p.2 : ZMod (2*m))) := by
  let p : Point := (x.val.1.val,x.val.2.val)
  have eq : x.val = ((p.1 : ZMod (2*m)), (p.2 : ZMod (2*m))) := by
    simp [p]
  refine ⟨p, (parity_iff m p).mp ?_, eq⟩
  have h := x.property
  rw [eq] at h
  exact h

/-- The finite state determines both integer residues, including negative lifts. -/
theorem residue_eq_of_cast (hm : 2*m = 2^e) {p q : Point}
    (h : ((p.1 : ZMod (2*m)), (p.2 : ZMod (2*m))) =
         ((q.1 : ZMod (2*m)), (q.2 : ZMod (2*m)))) :
    TMFan.residue e p = TMFan.residue e q := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [TMFan.residue_eq]
  have h₁' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h₁.symm
  have h₂' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h₂.symm
  rw [hm, Int.natCast_pow] at h₁' h₂'
  exact ⟨h₁',h₂'⟩

/-- Four copies of the reachability index set have the size of the network.
For depth below three the truncated exponent gives a stronger inequality. -/
theorem index_card [Fintype (TMReach.Target k)] (hm : 2*m = 2^e) (he : 3 ≤ e) :
    4 * Fintype.card (TMReach.Index e k) = 2*m*m * Fintype.card (TMReach.Target k) := by
  have hh : 8 * 2^(e-3) = 2*m := by
    rw [hm, show (8 : Nat) = 2^3 by decide, ← Nat.pow_add, Nat.add_sub_of_le he]
  have heq : 4 * 2^(e-3) = m := by omega
  simp only [TMReach.Index, Fintype.card_prod, Fintype.card_fin]
  rw [← Nat.mul_assoc 4, heq, ← hm]
  ac_rfl

universe u v
variable {α : Type u} {ι : Type v}

/-- The marked count of a network is exactly the length of its filtered list. -/
theorem filtered_length (S : TMMixing.Network α) (b : α → Bool) :
    TMMixing.card S b = (S.states.filter b).length := by
  unfold TMMixing.card TMMixing.total
  induction S.states with
  | nil => rfl
  | cons x xs ih => cases h : b x <;> simp [TMMixing.bit,h] at * <;> omega

/-- Any injection into the marked part of a network supplies a count lower bound. -/
theorem card_lower [Fintype ι] (S : TMMixing.Network α) (b : α → Bool)
    (f : ι → α) (hinj : Function.Injective f) (hb : ∀ i, b (f i) = true) :
    Fintype.card ι ≤ TMMixing.card S b := by
  classical
  rw [filtered_length]
  apply Nat.le_trans _ (List.toFinset_card_le _)
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h => hinj h)
  intro i _
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨S.all _, hb i⟩)

end TMRows
