import Std

/-!
# Repeated windows and a common time horizon (§4.3)

Schedules and local labels are indexed from zero, and only their prefix
of the stated length is used. True means a negative sign (-2).
-/
namespace TMWindows

universe u v

/-- Number of negative letters before position n. -/
def negatives (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => negatives s n + (if s n then 1 else 0)

private theorem monotone_neg (s : Nat → Bool) {i j : Nat} (h : i ≤ j) :
    negatives s i ≤ negatives s j ∧ negatives s j ≤ negatives s i + (j-i) := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
    by_cases hi : i = j+1
    · simp [hi]
    have := ih (by omega)
    simp only [negatives]
    split <;> omega

private theorem first_neg (s : Nat → Bool) (lo hi : Nat)
    (h : negatives s lo < negatives s hi) :
    ∃ i, lo ≤ i ∧ i < hi ∧ negatives s i = negatives s lo ∧ s i = true := by
  induction hi with
  | zero => simp [negatives] at h
  | succ hi ih =>
    by_cases he : negatives s lo < negatives s hi
    · obtain ⟨i, hi₁, hi₂, rest⟩ := ih he
      exact ⟨i, hi₁, by omega, rest⟩
    have hle : lo ≤ hi := by
      by_cases hh : hi+1 ≤ lo
      · have := (monotone_neg s hh).1
        omega
      omega
    have := (monotone_neg s hle).1
    rw [negatives] at h
    split at h <;> first | omega | exact ⟨hi, hle, by omega, by omega, by assumption⟩

/-- At i we see either (-,+) or (-,-,-). -/
def Good (s : Nat → Bool) (i : Nat) : Prop :=
  s i = true ∧ (s (i+1) = false ∨ (s (i+1) = true ∧ s (i+2) = true))

/-- At each chosen i, positions i,i+1 are available for the two
alternatives and then e steps are available for reset. -/
def Windows (s : Nat → Bool) (e lo hi : Nat) (starts : List Nat) : Prop :=
  (∀ i ∈ starts, lo ≤ i ∧ i+2+e ≤ hi ∧ Good s i) ∧
  starts.Pairwise (fun i j => i+2+e ≤ j)

/-- Disjoint good windows from a count of negatives only, without a gap bound. -/
theorem disjoint_windows (s : Nat → Bool) (e lo hi k : Nat)
    (h : negatives s lo + (e+3)*k ≤ negatives s hi) :
    ∃ starts, starts.length = k ∧ Windows s e lo hi starts := by
  induction k generalizing lo with
  | zero => exact ⟨[], rfl, by simp [Windows]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨p, hp, php, hpc, hps⟩ := first_neg s lo hi (by omega)
    have hspace := (monotone_neg s (Nat.le_of_lt php)).2
    have hgood : ∃ i, p ≤ i ∧ i ≤ p+1 ∧ Good s i := by
      cases h₁ : s (p+1) with
      | false => exact ⟨p, by omega, by omega, hps, Or.inl h₁⟩
      | true =>
        cases h₂ : s (p+2) with
        | false => exact ⟨p+1, by omega, by omega, h₁, Or.inl h₂⟩
        | true => exact ⟨p, by omega, by omega, hps, Or.inr ⟨h₁,h₂⟩⟩
    obtain ⟨i, il, ir, ig⟩ := hgood
    have hc := (monotone_neg s (i := p) (j := i+2+e) (by omega)).2
    obtain ⟨xs, hx, hxs, hpair⟩ := ih (i+2+e) (by omega)
    refine ⟨i :: xs, by simp [hx], ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨by omega, by omega, ig⟩
      · obtain ⟨l, r, g⟩ := hxs j hj
        exact ⟨by omega, r, g⟩
    · exact List.pairwise_cons.mpr ⟨fun j hj => (hxs j hj).1, hpair⟩

variable {α : Type u} {β : Type v}

private theorem split_filter (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega

private theorem small_fibres [DecidableEq β] (key : α → β) (palette : List β)
    (xs : List α) (k : Nat) (cover : ∀ x ∈ xs, key x ∈ palette)
    (few : ∀ c ∈ palette, (xs.filter fun x => decide (key x = c)).length ≤ k) :
    xs.length ≤ palette.length * k := by
  induction palette generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => have := cover x List.mem_cons_self
                   contradiction
  | cons c cs ih =>
    let p := fun x => decide (key x = c)
    have hc : (xs.filter p).length ≤ k := few c List.mem_cons_self
    have hr := ih (xs.filter (fun x => !(p x))) (by
      intro x hx
      obtain ⟨hx', h⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (cover x hx') with he | he
      · simp [p, he] at h
      · exact he) (by
      intro y hy
      have ht := few y (List.mem_cons_of_mem _ hy)
      have hsub : (xs.filter (fun x => !(p x))).Sublist xs := List.filter_sublist
      exact Nat.le_trans ((hsub.filter _).length_le) ht)
    have := split_filter p xs
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- Pigeonhole with order preserved. No assumption that the palette
has distinct entries is necessary. -/
theorem monochromatic_sublist (key : α → β) (palette : List β)
    (xs : List α) (k : Nat) (cover : ∀ x ∈ xs, key x ∈ palette)
    (many : palette.length * k < xs.length) :
    ∃ c ∈ palette, ∃ ys : List α, ys.Sublist xs ∧ ys.length = k+1 ∧
      ∀ x ∈ ys, key x = c := by
  classical
  apply Classical.byContradiction
  intro h
  apply Nat.not_le_of_gt many
  apply small_fibres key palette xs k cover
  intro c hc
  let zs := xs.filter fun x => decide (key x = c)
  change zs.length ≤ k
  by_cases hl : k+1 ≤ zs.length
  · apply False.elim
    apply h
    refine ⟨c, hc, zs.take (k+1), (List.take_sublist _ _).trans List.filter_sublist,
      List.length_take_of_le hl, ?_⟩
    intro x hx
    have hmem : x ∈ zs := (List.take_sublist _ _).subset hx
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · omega

def pairs (labels : List α) : List (α × α) :=
  labels.flatMap fun x => labels.map fun y => (x,y)

theorem pairs_length (labels : List α) :
    (pairs labels).length = labels.length * labels.length := by
  have hh (xs : List α) :
      (xs.flatMap fun x => labels.map fun y => (x,y)).length = xs.length * labels.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  exact hh labels

/-- With D³ windows and ≤ D local labels there are D ordered, disjoint
windows with identical pairs of labels. Both boundary reserves have size e. -/
theorem repeated_windows (s : Nat → Bool) (e n D : Nat)
    (label : Nat → α) (labels : List α) (size : labels.length ≤ D) (pos : 0 < D)
    (cover : ∀ i, i < n → label i ∈ labels)
    (many : 2*e + (e+3)*D^3 ≤ negatives s n) :
    ∃ a ∈ labels, ∃ b ∈ labels, ∃ starts : List Nat,
      starts.length = D ∧ Windows s e e (n-e) starts ∧
      ∀ i ∈ starts, label i = a ∧ label (i+1) = b := by
  have h₁ := (monotone_neg s (Nat.zero_le e)).2
  have h₂ := (monotone_neg s (Nat.sub_le n e)).2
  simp only [negatives, Nat.sub_zero] at h₁
  obtain ⟨xs, hx, hxs, hp⟩ := disjoint_windows s e e (n-e) (D^3) (by omega)
  let key := fun i => (label i, label (i+1))
  have hcover : ∀ i ∈ xs, key i ∈ pairs labels := by
    intro i hi
    have := (hxs i hi).2.1
    exact List.mem_flatMap.mpr ⟨label i, cover i (by omega), List.mem_map.mpr
      ⟨label (i+1), cover (i+1) (by omega), rfl⟩⟩
  have hcount : (pairs labels).length * (D-1) < xs.length := by
    rw [pairs_length, hx, show D^3 = D*D*D by simp [Nat.pow_succ]]
    have hpos := Nat.mul_pos pos pos
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul size size))
      (Nat.mul_lt_mul_of_pos_left (by omega) hpos)
  obtain ⟨⟨a,b⟩, hab, ys, sub, len, same⟩ :=
    monochromatic_sublist key (pairs labels) xs (D-1) hcover hcount
  obtain ⟨a', ha, hb⟩ := List.mem_flatMap.mp hab
  obtain ⟨b', hb, heq⟩ := List.mem_map.mp hb
  cases heq
  refine ⟨a,ha,b,hb,ys,by omega, ⟨fun i hi => hxs i (sub.subset hi), hp.sublist sub⟩, ?_⟩
  intro i hi
  exact Prod.mk.inj (same i hi)

/-! The group part is expressed as an action on a finite set. In the
application the two letters are right translations by the repeated pair.
The proof works for any two injective actions, without group axioms. -/

/-- Reachability allowing either forward or inverse letters. -/
inductive Orbit (step : α → Bool → α) (x : α) : α → Prop
  | start : Orbit step x x
  | forward {y : α} (h : Orbit step x y) (b : Bool) : Orbit step x (step y b)
  | backward {y : α} (b : Bool) (h : Orbit step x (step y b)) : Orbit step x y

private theorem two_equal (colors : List α) (cover : ∀ x, x ∈ colors)
    (f : Nat → α) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨c, _, ys, sub, len, mono⟩ :=
    monochromatic_sublist f colors (List.range (colors.length+1)) 1
      (fun _ _ => cover _) (by simp)
  obtain ⟨i,z,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] from fun e => by simp [e] at len)
  obtain ⟨j,z,rfl⟩ := List.exists_cons_of_ne_nil
    (show z ≠ [] from fun e => by simp [e] at len)
  have ord := List.pairwise_lt_range.sublist sub
  exact ⟨i,j,(List.pairwise_cons.mp ord).1 j List.mem_cons_self,
    (mono i List.mem_cons_self).trans
      (mono j (List.mem_cons_of_mem _ List.mem_cons_self)).symm⟩

private theorem last_repeat (step : α → Bool → α) (b : Bool) (x : α) (n : Nat) :
    (List.replicate (n+1) b).foldl step x =
    step ((List.replicate n b).foldl step x) b := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, List.replicate_succ, List.foldl_cons]

/-- An inverse step on a finite set is already a positive word. -/
theorem inverse_word (step : α → Bool → α) (colors : List α) (cover : ∀ x, x ∈ colors)
    (b : Bool) (inj : Function.Injective (fun x => step x b)) (x : α) :
    ∃ w : List Bool, w.foldl step (step x b) = x := by
  obtain ⟨i,j,lt,eq⟩ :=
    two_equal colors cover (fun n => (List.replicate n b).foldl step x)
  change (List.replicate i b).foldl step x = (List.replicate j b).foldl step x at eq
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [List.replicate_succ, List.foldl_cons] at eq
      exact ⟨List.replicate j b, eq.symm⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [last_repeat, last_repeat] at eq
      exact ih j (by omega) (inj eq)

theorem forward_word (step : α → Bool → α) (colors : List α) (cover : ∀ x, x ∈ colors)
    (inj : ∀ b, Function.Injective (fun x => step x b)) {x y : α}
    (h : Orbit step x y) : ∃ w : List Bool, w.foldl step x = y := by
  induction h with
  | start => exact ⟨[], rfl⟩
  | forward _ b ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨w ++ [b], by simp [hw]⟩
  | @backward y b _ ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := inverse_word step colors cover b (inj b) y
    exact ⟨w ++ v, by rw [List.foldl_append, hw, hv]⟩

/-- The initial state and every subsequent vertex, in chronological order. -/
def visits (step : α → Bool → α) (x : α) : List Bool → List α
  | [] => [x]
  | b :: w => x :: visits step (step x b) w

theorem visits_length (step : α → Bool → α) (x : α) (w : List Bool) :
    (visits step x w).length = w.length+1 := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp [visits, ih]

private theorem suffix_from (step : α → Bool → α) (x : α) (w : List Bool)
    (y : α) (mem : y ∈ visits step x w) :
    ∃ v : List Bool, v.foldl step y = w.foldl step x ∧
      (visits step y v).Sublist (visits step x w) := by
  induction w generalizing x with
  | nil =>
    simp [visits] at mem
    subst y
    exact ⟨[],rfl,List.Sublist.refl _⟩
  | cons b w ih =>
    rw [visits] at mem ⊢
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨b :: w, rfl, List.Sublist.refl _⟩
    obtain ⟨v,hv,hs⟩ := ih _ h
    exact ⟨v,hv,hs.cons _⟩

/-- Loop erasure: a forward walk can be replaced by one with no repeated vertex. -/
theorem erase_loops (step : α → Bool → α) (x : α) (w : List Bool) :
    ∃ v : List Bool, v.foldl step x = w.foldl step x ∧ (visits step x v).Nodup := by
  induction w generalizing x with
  | nil => exact ⟨[],rfl,by simp [visits]⟩
  | cons b w ih =>
    obtain ⟨v, hv, hn⟩ := ih (step x b)
    by_cases h : x ∈ visits step (step x b) v
    · obtain ⟨t,ht,hs⟩ := suffix_from step _ _ _ h
      exact ⟨t,ht.trans hv,hn.sublist hs⟩
    · exact ⟨b :: v, hv, List.nodup_cons.mpr ⟨h,hn⟩⟩

private theorem list_bound (xs ys : List α) (hn : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hn
    have hm : x ∈ ys := sub List.mem_cons_self
    have hp := List.length_pos_of_mem hm
    have hlen := ih (ys.erase x) hn (by
      intro y hy
      have hne : y ≠ x := by intro e; subst y; exact h hy
      exact (List.mem_erase_of_ne hne).mpr (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hm] at hlen
    rw [List.length_cons]
    omega

/-- Every member of the orbit is a positive word of length < card. -/
theorem short_word (step : α → Bool → α) (colors : List α) (cover : ∀ x, x ∈ colors)
    (inj : ∀ b, Function.Injective (fun x => step x b)) {x y : α}
    (h : Orbit step x y) :
    ∃ w : List Bool, w.length < colors.length ∧ w.foldl step x = y := by
  obtain ⟨w, hw⟩ := forward_word step colors cover inj h
  obtain ⟨v, hv, hn⟩ := erase_loops step x w
  have he := list_bound _ colors hn (fun _ _ => cover _)
  rw [visits_length] at he
  exact ⟨v,he,hv.trans hw⟩

/-- None is the idle choice in a window. -/
def idle (step : α → Bool → α) (x : α) : Option Bool → α
  | none => x
  | some b => step x b

private theorem padding (step : α → Bool → α) (x : α) (k : Nat) :
    (List.replicate k none).foldl (idle step) x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.foldl_cons]; exact ih

/-- Idle choices put all targets at the same prescribed horizon. -/
theorem fixed_horizon (step : α → Bool → α) (colors : List α)
    (cover : ∀ x, x ∈ colors) (inj : ∀ b, Function.Injective (fun x => step x b))
    {x y : α} (h : Orbit step x y) (D : Nat) (size : colors.length ≤ D+1) :
    ∃ w : List (Option Bool), w.length = D ∧ w.foldl (idle step) x = y := by
  obtain ⟨v, hv, he⟩ := short_word step colors cover inj h
  refine ⟨v.map some ++ List.replicate (D-v.length) none, ?_, ?_⟩
  · rw [List.length_append, List.length_map, List.length_replicate]
    omega
  · rw [List.foldl_append, padding, List.foldl_map]
    exact he

/-- Standard group laws, with no finiteness assumption here. -/
structure GroupLaw (α : Type u) where
  one : α
  mul : α → α → α
  inv : α → α
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one

/-- Elements generated by a,b under identity, multiplication and inverse. -/
inductive Generated (G : GroupLaw α) (a b : α) : α → Prop
  | identity : Generated G a b G.one
  | first : Generated G a b a
  | second : Generated G a b b
  | product {u v} : Generated G a b u → Generated G a b v → Generated G a b (G.mul u v)
  | inverse {u} : Generated G a b u → Generated G a b (G.inv u)

/-- False chooses the first generator, true the second. -/
def translation (G : GroupLaw α) (a b : α) (x : α) (flag : Bool) :=
  G.mul x (if flag then b else a)

theorem translation_injective (G : GroupLaw α) (a b : α) (flag : Bool) :
    Function.Injective (fun x => translation G a b x flag) := by
  intro x y h
  let g := if flag then b else a
  change G.mul x g = G.mul y g at h
  have he := congrArg (fun z => G.mul z (G.inv g)) h
  simpa only [G.assoc, G.mul_inv, G.mul_one] using he

private theorem invert_path (G : GroupLaw α) {a b x y : α}
    (h : Orbit (translation G a b) x y) : Orbit (translation G a b) y x := by
  have go : ∀ z, Orbit (translation G a b) z y → Orbit (translation G a b) z x := by
    induction h with
    | start => exact fun _ h => h
    | forward _ c ih => exact fun _ h => ih _ (.backward c h)
    | backward c _ ih => exact fun _ h => ih _ (.forward h c)
  exact go _ .start

private theorem append_path (step : α → Bool → α) {x y z : α}
    (h : Orbit step x y) (h' : Orbit step y z) : Orbit step x z := by
  induction h' with
  | start => exact h
  | forward _ b ih => exact .forward ih b
  | backward b _ ih => exact .backward b ih

/-- Multiplication by every generated element is realized by a walk with
forward or inverse generator edges. -/
theorem generated_orbit (G : GroupLaw α) {a b y : α} (h : Generated G a b y)
    (x : α) : Orbit (translation G a b) x (G.mul x y) := by
  induction h generalizing x with
  | identity => rw [G.mul_one]; exact .start
  | first => exact Orbit.forward .start false
  | second => exact Orbit.forward .start true
  | product _ _ ih jh =>
    rw [← G.assoc]
    exact append_path _ (ih _) (jh _)
  | @inverse u _ ih =>
    have hh := ih (G.mul x (G.inv u))
    rw [G.assoc, G.inv_mul, G.mul_one] at hh
    exact invert_path G hh

/-- All elements of a subgroup generated by two elements of any finite
group can be obtained by direct choices with a common fixed horizon. -/
theorem group_horizon (G : GroupLaw α) (labels : List α) (cover : ∀ x, x ∈ labels)
    {a b y : α} (h : Generated G a b y) (D : Nat) (size : labels.length ≤ D+1) :
    ∃ w : List (Option Bool), w.length = D ∧
      w.foldl (idle (translation G a b)) G.one = y := by
  have hh := generated_orbit G h G.one
  rw [G.one_mul] at hh
  exact fixed_horizon _ labels cover (translation_injective G a b) hh D size

/-- The positions at which to deviate from the all-A baseline.
The two alternatives in each window are mutually exclusive. -/
def selected : List Nat → List (Option Bool) → List Nat
  | [], _ => []
  | _, [] => []
  | _ :: is, none :: cs => selected is cs
  | i :: is, some false :: cs => i :: selected is cs
  | i :: is, some true :: cs => (i+1) :: selected is cs

theorem selected_mem (starts : List Nat) (choices : List (Option Bool))
    {j : Nat} (hj : j ∈ selected starts choices) :
    ∃ i ∈ starts, j = i ∨ j = i+1 := by
  induction starts generalizing choices with
  | nil => simp [selected] at hj
  | cons i is ih =>
    have tail (cs : List (Option Bool)) (h : j ∈ selected is cs) :
        ∃ k ∈ i :: is, j = k ∨ j = k+1 := by
      obtain ⟨k, hk, he⟩ := ih _ h
      exact ⟨k,List.mem_cons_of_mem _ hk,he⟩
    cases choices with
    | nil => simp [selected] at hj
    | cons c cs =>
      cases c with
      | none => exact tail cs hj
      | some b =>
        cases b with
        | false =>
          rcases List.mem_cons.mp hj with h | h
          · exact ⟨i,List.mem_cons_self,Or.inl h⟩
          · exact tail cs h
        | true =>
          rcases List.mem_cons.mp hj with h | h
          · exact ⟨i,List.mem_cons_self,Or.inr h⟩
          · exact tail cs h

/-- After each selected B, there are at least e steps before the next B. -/
theorem selected_spacing (e : Nat) (starts : List Nat) (choices : List (Option Bool))
    (h : starts.Pairwise (fun i j => i+2+e ≤ j)) :
    (selected starts choices).Pairwise (fun i j => i+1+e ≤ j) := by
  induction starts generalizing choices with
  | nil => simp [selected]
  | cons i is ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp h
    cases choices with
    | nil => simp [selected]
    | cons c cs =>
      have lower : ∀ j ∈ selected is cs, i+2+e ≤ j := by
        intro j hj
        obtain ⟨k,hk,eq⟩ := selected_mem is cs hj
        have := hl k hk
        omega
      cases c with
      | none => exact ih cs hr
      | some b =>
        cases b <;> simp only [selected, List.pairwise_cons] <;>
          exact ⟨fun j hj => by have := lower j hj; omega, ih cs hr⟩

/-- The chronological product of actual local labels agrees with the
padded two-generator word, when all selected windows have the same pair. -/
theorem selected_product (G : GroupLaw α) (label : Nat → α) (a b : α)
    (starts : List Nat) (choices : List (Option Bool)) (x : α)
    (len : starts.length = choices.length)
    (same : ∀ i ∈ starts, label i = a ∧ label (i+1) = b) :
    (selected starts choices).foldl (fun z i => G.mul z (label i)) x =
    choices.foldl (idle (translation G a b)) x := by
  induction starts generalizing choices x with
  | nil =>
    cases choices with
    | nil => rfl
    | cons => simp at len
  | cons i is ih =>
    cases choices with
    | nil => simp at len
    | cons c cs =>
      have hh := same i List.mem_cons_self
      have tail := ih cs (len := Nat.succ.inj len)
        (same := fun j hj => same j (List.mem_cons_of_mem _ hj))
      cases c with
      | none => exact tail x
      | some b' =>
        cases b' <;> simp only [selected, List.foldl_cons, hh.1, hh.2, tail] <;> rfl

/-- Combined result. The repeated pair and its D windows are fixed before
choosing a target. The active positions are separated by at least e idle
steps and their ordered product is exactly the desired group element. -/
theorem window_group_reachability (s : Nat → Bool) (e n D : Nat)
    (G : GroupLaw α) (label : Nat → α) (labels : List α)
    (size : labels.length ≤ D) (cover : ∀ x, x ∈ labels)
    (many : 2*e + (e+3)*D^3 ≤ negatives s n) :
    ∃ a b : α, ∃ starts : List Nat,
      starts.length = D ∧ Windows s e e (n-e) starts ∧
      (∀ i ∈ starts, label i = a ∧ label (i+1) = b) ∧
      ∀ y, Generated G a b y → ∃ choices : List (Option Bool),
        choices.length = D ∧
        (∀ i ∈ selected starts choices, e ≤ i ∧ i+1+e ≤ n-e) ∧
        (selected starts choices).Pairwise (fun i j => i+1+e ≤ j) ∧
        (selected starts choices).foldl (fun z i => G.mul z (label i)) G.one = y := by
  have hp := List.length_pos_of_mem (cover G.one)
  obtain ⟨a,_,b,_,starts,len,hw,same⟩ := repeated_windows s e n D label labels size
    (by omega) (fun _ _ => cover _) many
  refine ⟨a,b,starts,len,hw,same,?_⟩
  intro y hy
  obtain ⟨choices, hc, he⟩ := group_horizon G labels cover hy D (by omega)
  refine ⟨choices,hc,?_,selected_spacing e starts choices hw.2,?_⟩
  · intro i hi
    obtain ⟨k,hk,eq⟩ := selected_mem starts choices hi
    obtain ⟨l,r,_⟩ := hw.1 k hk
    omega
  · rw [selected_product G label a b starts choices G.one (len.trans hc.symm) same, he]

end TMWindows
