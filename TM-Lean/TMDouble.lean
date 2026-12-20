import TMMixing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Binary balance for the actual mixed-parity rows (§4.3)

We work modulo any even positive modulus 2m, in particular with m=2^(e−1).
A forward edge records its branch at entry and the discarded high bit of the
doubled coordinate at exit. It is a permutation of State × Bool, even after
adjoining a second component on which the same branch acts by a permutation.
-/
namespace TMDouble

noncomputable section
open TMMixing
universe u v
variable {α : Type u} {β : Type v}

/-- The input endpoint of an incoming edge numbered by a Boolean. -/
def incoming (P : Nat → Equiv.Perm (α × Bool)) (t : Nat) (y : α) (c : Bool) :=
  ((P t).symm (y,c)).1

/-- The two presentations of an edge have exactly the same endpoints. -/
theorem incoming_iff (P : Nat → Equiv.Perm (α × Bool)) (t : Nat) (x y : α) :
    (∃ c, incoming P t y c = x) ↔ (∃ b, (P t (x,b)).1 = y) := by
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨((P t).symm (y,c)).2, ?_⟩
    simp [incoming]
  · rintro ⟨b,rfl⟩
    exact ⟨(P t (x,b)).2, by simp [incoming]⟩

/-- Sum over the inverse edge permutation. The two incoming edges need not
originate in different states. -/
theorem balance [Fintype α] (P : Nat → Equiv.Perm (α × Bool)) (t : Nat)
    (f : α → Nat) :
    total Finset.univ.toList (fun y => f (incoming P t y false) + f (incoming P t y true)) =
    2 * total Finset.univ.toList f := by
  have h := (P t).symm.sum_comp (fun z => f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  unfold total incoming
  rw [Finset.sum_map_toList, Finset.sum_map_toList, two_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  rw [Finset.sum_add_distrib, add_comm]
  exact h

/-- Actual TMMixing.Network, ready for its Route, Wide and mixing lemmas. -/
def network [Fintype α] (P : Nat → Equiv.Perm (α × Bool)) : Network α where
  states := Finset.univ.toList
  nodup := Finset.nodup_toList _
  all := by simp
  pred := incoming P
  balance := balance P

theorem route_step [Fintype α] (P : Nat → Equiv.Perm (α × Bool)) {s t : Nat} {x y : α}
    (h : Route (network P) s x t y) (b : Bool) :
    Route (network P) s x (t+1) (P t (y,b)).1 := by
  obtain ⟨c,hc⟩ := (incoming_iff P t y (P t (y,b)).1).mpr ⟨b,rfl⟩
  apply Route.next c
  change Route _ _ _ _ (incoming P t _ c)
  rw [hc]
  exact h

/-- Odd modulus only (e = 0): retain the branch itself as incoming index. -/
def oddEdge (p : Bool → Equiv.Perm β) : Equiv.Perm (β × Bool) where
  toFun z := (p z.2 z.1, z.2)
  invFun z := ((p z.2).symm z.1, z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

/-- The same branch controls both factors. -/
def joined (q : Equiv.Perm (α × Bool)) (p : Bool → Equiv.Perm β) :
    Equiv.Perm ((α × β) × Bool) where
  toFun z := ((q (z.1.1,z.2) |>.1, p z.2 z.1.2), (q (z.1.1,z.2)).2)
  invFun z := (((q.symm (z.1.1,z.2)).1, (p (q.symm (z.1.1,z.2)).2).symm z.1.2),
    (q.symm (z.1.1,z.2)).2)
  left_inv := by rintro ⟨⟨a,b⟩,c⟩; simp
  right_inv := by rintro ⟨⟨a,b⟩,c⟩; simp

variable {m : Nat} [NeZero m]

/-- The parity map on Z/(2m). -/
def parity (m : Nat) : ZMod (2*m) →+* ZMod 2 :=
  ZMod.castHom (Nat.dvd_mul_right 2 m) (ZMod 2)

/-- Mixed-parity row. -/
abbrev Row (m : Nat) :=
  {r : ZMod (2*m) × ZMod (2*m) // parity m (r.1 + r.2) = 1}

def twice (neg : Bool) (x : ZMod (2*m)) := if neg then -(x+x) else x+x

def high (x : ZMod (2*m)) : Bool := decide (m ≤ x.val)

omit [NeZero m] in
private theorem twice_parity (neg : Bool) (x : ZMod (2*m)) :
    parity m (twice neg x) = 0 := by
  have h : parity m x + parity m x = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  cases neg <;> simp [twice, h]

private theorem twice_cancel {neg : Bool} {x y : ZMod (2*m)}
    (hd : twice neg x = twice neg y) (hh : high x = high y) : x = y := by
  have he : x+x = y+y := by
    cases neg
    · exact hd
    · exact neg_injective hd
  have h := congrArg ZMod.val he
  rw [ZMod.val_add, ZMod.val_add] at h
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  apply ZMod.val_injective
  by_cases l : m ≤ x.val
  · have r : m ≤ y.val := of_decide_eq_true (hh.symm.trans (decide_eq_true l))
    rw [Nat.mod_eq_sub_mod (show x.val+x.val ≥ 2*m by omega),
        Nat.mod_eq_sub_mod (show y.val+y.val ≥ 2*m by omega),
        Nat.mod_eq_of_lt (show x.val+x.val-2*m < 2*m by omega),
        Nat.mod_eq_of_lt (show y.val+y.val-2*m < 2*m by omega)] at h
    omega
  · have r : ¬ m ≤ y.val := by
      intro hr
      have : high x = true := hh.trans (decide_eq_true hr)
      exact l (of_decide_eq_true this)
    rw [Nat.mod_eq_of_lt (show x.val+x.val < 2*m by omega),
        Nat.mod_eq_of_lt (show y.val+y.val < 2*m by omega)] at h
    omega

/-- The two row updates, false for A and true for B. -/
def update (neg : Bool) (r : Row m) : Bool → Row m
  | false => ⟨(twice neg r.val.1, r.val.1+r.val.2), by
      change parity m (twice neg _ + (_ + _)) = 1
      rw [map_add, twice_parity, zero_add, r.property]⟩
  | true => ⟨(r.val.1+r.val.2, twice neg r.val.2), by
      change parity m ((_ + _) + twice neg _) = 1
      rw [map_add, twice_parity, add_zero, r.property]⟩

def liftEdge (neg : Bool) (z : Row m × Bool) : Row m × Bool :=
  (update neg z.1 z.2, high (if z.2 then z.1.val.2 else z.1.val.1))

omit [NeZero m] in
theorem recover_branch (neg : Bool) (r : Row m) (b : Bool) :
    parity m (update neg r b).val.1 = (if b then 1 else 0) := by
  cases b
  · exact twice_parity _ _
  · exact r.property

theorem lift_injective (neg : Bool) : Function.Injective (liftEdge (m:=m) neg) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  obtain ⟨hr,hh⟩ := Prod.mk.inj h
  change update neg x b = update neg y c at hr
  have hp := congrArg (fun z : Row m => parity m z.val.1) hr
  rw [recover_branch, recover_branch] at hp
  have he : b = c := by
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
      zero_ne_one, one_ne_zero]
  subst c
  have eq := congrArg Subtype.val hr
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  cases b with
  | false =>
    have hx : x.val.1 = y.val.1 := twice_cancel (congrArg Prod.fst eq) hh
    have hs : x.val.1+x.val.2 = y.val.1+y.val.2 := congrArg Prod.snd eq
    rw [hx] at hs
    exact Prod.ext hx (add_left_cancel hs)
  | true =>
    have hy : x.val.2 = y.val.2 := twice_cancel (congrArg Prod.snd eq) hh
    have hs : x.val.1+x.val.2 = y.val.1+y.val.2 := congrArg Prod.fst eq
    rw [hy] at hs
    exact Prod.ext (add_right_cancel hs) hy

/-- The actual signed maps together with their discarded bit form a permutation. -/
def rowEdge (m : Nat) [NeZero m] (neg : Bool) : Equiv.Perm (Row m × Bool) :=
  Equiv.ofBijective (liftEdge neg) (Finite.injective_iff_bijective.mp (lift_injective neg))

/-- Full time-dependent dynamics with even modulus 2m and arbitrary finite
second coordinate, e.g. the normalised odd matrix in §4.3. -/
def mixedNetwork (m : Nat) [NeZero m] [Fintype β]
    (sign : Nat → Bool) (p : Nat → Bool → Equiv.Perm β) :
    Network (Row m × β) :=
  network (fun t => joined (rowEdge m (sign t)) (p t))

def advance (sign : Nat → Bool) (p : Nat → Bool → Equiv.Perm β)
    (t : Nat) (x : Row m × β) (b : Bool) : Row m × β :=
  (update (sign t) x.1 b, p t b x.2)

theorem mixed_incoming_iff [Fintype β] (sign : Nat → Bool) (p : Nat → Bool → Equiv.Perm β)
    (t : Nat) (x y : Row m × β) :
    (∃ c, (mixedNetwork m sign p).pred t y c = x) ↔
    (∃ b, advance sign p t x b = y) :=
  incoming_iff (fun t => joined (rowEdge m (sign t)) (p t)) t x y

theorem mixed_route [Fintype β] (sign : Nat → Bool) (p : Nat → Bool → Equiv.Perm β)
    {s t : Nat} {x y : Row m × β} (h : Route (mixedNetwork m sign p) s x t y)
    (b : Bool) :
    Route (mixedNetwork m sign p) s x (t+1) (advance sign p t y b) :=
  route_step (fun t => joined (rowEdge m (sign t)) (p t)) h b

theorem mixed_balance [Fintype β] (sign : Nat → Bool) (p : Nat → Bool → Equiv.Perm β)
    (t : Nat) (f : Row m × β → Nat) :
    let S := mixedNetwork m sign p
    total S.states (fun y => f (S.pred t y false) + f (S.pred t y true)) =
    2 * total S.states f :=
  (mixedNetwork m sign p).balance t f

/-- Double counting with arbitrary weights on ordered pairs of vertices.
This preserves branch multiplicities, not just the support of the walk. -/
theorem edge_sum [Fintype α] (P : Nat → Equiv.Perm (α × Bool)) (t : Nat)
    (f : α → α → Nat) :
    (∑ x, ∑ b, f x (P t (x,b)).1) =
      ∑ y, ∑ c, f (incoming P t y c) y := by
  have h := Equiv.sum_comp (P t) (fun z => f ((P t).symm z).1 z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [Equiv.symm_apply_apply, incoming] using h

theorem mixed_edge_sum [Fintype β] (sign : Nat → Bool) (p : Nat → Bool → Equiv.Perm β)
    (t : Nat) (f : (Row m × β) → (Row m × β) → Nat) :
    (∑ x, ∑ b, f x (advance sign p t x b)) =
      ∑ y, ∑ c, f ((mixedNetwork m sign p).pred t y c) y :=
  edge_sum (fun t => joined (rowEdge m (sign t)) (p t)) t f

/-- Adding one to a coordinate interchanges the two parity classes. -/
def flip (m : Nat) :
    Row m ≃ {r : ZMod (2*m) × ZMod (2*m) // ¬ parity m (r.1 + r.2) = 1} where
  toFun r := ⟨(r.val.1,r.val.2+1), by
    change parity m (r.val.1 + (r.val.2 + 1)) ≠ 1
    rw [← add_assoc, map_add, map_one, r.property]
    decide⟩
  invFun r := ⟨(r.val.1,r.val.2-1), by
    change parity m (r.val.1 + (r.val.2 - 1)) = 1
    rw [← add_sub_assoc, map_sub, map_one]
    have h : ∀ z : ZMod 2, z ≠ 1 → z - 1 = 1 := by decide
    exact h _ r.property⟩
  left_inv := by rintro ⟨⟨x,y⟩,h⟩; simp
  right_inv := by rintro ⟨⟨x,y⟩,h⟩; simp

theorem row_count (m : Nat) [NeZero m] :
    Fintype.card (Row m) = 2*m*m := by
  have h := Fintype.card_congr (flip m)
  rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, Nat.mul_left_comm (2*m) 2 m] at h
  change Fintype.card (Row m) = 2*(2*m*m) - Fintype.card (Row m) at h
  omega

theorem mixed_size [Fintype β] (sign : Nat → Bool) (p : Nat → Bool → Equiv.Perm β) :
    size (mixedNetwork m sign p) = 2*m*m * Fintype.card β := by
  unfold size mixedNetwork network
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_prod, row_count]

/-- Dyadic specialization m = 2^e, hence modulus 2^(e+1). -/
theorem dyadic_size (e : Nat) [Fintype β] (sign : Nat → Bool)
    (p : Nat → Bool → Equiv.Perm β) :
    size (mixedNetwork (2^e) sign p) = 2^(2*e+1) * Fintype.card β := by
  rw [mixed_size, Nat.pow_succ', Nat.two_mul e, Nat.pow_add, Nat.mul_assoc 2 (2^e) (2^e)]


/-- The case without a factor of two in the modulus. -/
def oddNetwork [Fintype β] (p : Nat → Bool → Equiv.Perm β) : Network β :=
  network (fun t => oddEdge (p t))

theorem odd_route [Fintype β] (p : Nat → Bool → Equiv.Perm β)
    {s t : Nat} {x y : β} (h : Route (oddNetwork p) s x t y) (b : Bool) :
    Route (oddNetwork p) s x (t+1) (p t b y) :=
  route_step (fun t => oddEdge (p t)) h b

theorem odd_size [Fintype β] (p : Nat → Bool → Equiv.Perm β) :
    size (oddNetwork p) = Fintype.card β := by
  unfold size oddNetwork network
  simp only [Finset.length_toList, Finset.card_univ]

/-- The cap of §4.2 on the concrete network. Wide-block coverage remains
an explicit hypothesis: this theorem does not assume a bound on gaps. -/
theorem mixed_mixing [Fintype β] (sign : Nat → Bool) (p : Nat → Bool → Equiv.Perm β)
    {T D s j : Nat} (P : Law (mixedNetwork m sign p) T D) (hj : j ≤ T)
    (blocks : Blocks (mixedNetwork m sign p) s
      ((2^(2*m*m * Fintype.card β) * (2*m*m * Fintype.card β)) *
        (2*m*m * Fintype.card β)) j) :
    ∀ x, (2*m*m * Fintype.card β) * P.p j x ≤ 8 * D := by
  have h := mixing (s := s) P hj
  rw [mixed_size] at h
  exact h blocks

end
end TMDouble
