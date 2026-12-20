import TMPositiveRun

/-!
# From an exact lifted torus orbit to one run's probability bound

The common denominator of the exact trajectory Y and the observations X
is D * 2^(W+1), with D positive. All coordinates are integer numerators,
with representatives allowed to differ by multiples of that denominator.
Membership of the W-grid is exactly divisibility by 2D in both coordinates.
The first failure on a constant-threshold run has depth exactly W+1.
We prove this by a one-step calculation and deduce annihilation by the
entire prefix from the trajectory congruences, not as an additional input.

As in TMPositiveRun, the scalar doubling rule on observations is an explicit
hypothesis. The error bound is imposed only on a successful path, not on the
distribution of the still-unrevealed bits. The singleton terminal theorem
does not require any earlier depth or observation estimates.
-/

namespace TMCrossing
open TMSelector TMKernel TMBridge TMPositiveRun

def period (D : Int) (W : Nat) := D * (2 : Int)^(W+1)
def Cong (N : Int) (p q : Col) : Prop := N ∣ p.1 - q.1 ∧ N ∣ p.2 - q.2
def Div (N : Int) (p : Col) : Prop := N ∣ p.1 ∧ N ∣ p.2
def scale (N : Int) (p : Col) : Col := (N*p.1, N*p.2)

/-- A torus error strictly below 1/(4 * 2^(W+1)) per coordinate. -/
def Near (D : Int) (W : Nat) (x y : Col) : Prop :=
  ∃ u : Col, Cong (period D W) u y ∧
    (-D < 4*(x.1-u.1) ∧ 4*(x.1-u.1) < D ∧
     -D < 4*(x.2-u.2) ∧ 4*(x.2-u.2) < D)

/-- Step i+1 reads the zero-based bit i. Earlier means closer to the output. -/
def Traj (N : Int) (s w : Word) (j : Nat) (Y : Nat → Col) : Prop :=
  Div N (Y 0) ∧ ∀ i, i < j →
    Cong N (step (s[i]?.getD false) (w[i]?.getD false) (Y (i+1))) (Y i)

def crossing (D : Int) (a b W : Nat) (s : Word) (X : Obs) (w : Word) : Prop :=
  ∃ (j : Nat) (Y : Nat → Col), a ≤ j ∧ j ≤ b ∧ Traj (period D W) s w j Y ∧
    (∀ i, i < j → Div (2*D) (Y i)) ∧ ¬ Div (2*D) (Y j) ∧
    (∀ i, a ≤ i → i ≤ j → Near D W (X i (w.drop i)) (Y i))

def finalEvent (D : Int) (W : Nat) (s : Word) (X : Obs) (w : Word) : Prop :=
  ∃ Y, Traj (period D W) s w s.length Y ∧ Div D (Y s.length) ∧
    ¬ Div (2*D) (Y s.length) ∧ Near D W (X s.length (w.drop s.length)) (Y s.length)

theorem twice_dvd_period (D : Int) (W : Nat) : 2*D ∣ period D W := by
  refine ⟨(2 : Int)^W, ?_⟩
  rw [period, Int.pow_succ]
  grind

theorem cong_trans {N : Int} {p q r : Col} (hp : Cong N p q) (hq : Cong N q r) :
    Cong N p r := by
  unfold Cong at *
  rw [show p.1-r.1=p.1-q.1+(q.1-r.1) by omega,
      show p.2-r.2=p.2-q.2+(q.2-r.2) by omega]
  exact ⟨Int.dvd_add hp.1 hq.1,Int.dvd_add hp.2 hq.2⟩

theorem div_of_cong {K N : Int} {p q : Col} (h : K ∣ N) (hc : Cong N p q)
    (hq : Div K q) : Div K p := by
  have h1 := Int.dvd_add (Int.dvd_trans h hc.1) hq.1
  have h2 := Int.dvd_add (Int.dvd_trans h hc.2) hq.2
  simpa [Div] using And.intro h1 h2

theorem div_back {K N : Int} {p q : Col} (h : K ∣ N) (hc : Cong N p q)
    (hp : Div K p) : Div K q := by
  have h1 := Int.dvd_sub hp.1 (Int.dvd_trans h hc.1)
  have h2 := Int.dvd_sub hp.2 (Int.dvd_trans h hc.2)
  rw [show p.1-(p.1-q.1)=q.1 by omega] at h1
  rw [show p.2-(p.2-q.2)=q.2 by omega] at h2
  exact ⟨h1,h2⟩

theorem step_cong (s c : Bool) {N : Int} {p q : Col} (h : Cong N p q) :
    Cong N (step s c p) (step s c q) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  refine ⟨⟨(step s c (x,y)).1,?_⟩,⟨(step s c (x,y)).2,?_⟩⟩ <;>
    cases s <;> cases c <;> simp [step] <;> grind

theorem step_scale (s c : Bool) (D : Int) (p : Col) :
    step s c (scale D p) = scale D (step s c p) := by
  cases s <;> cases c <;> simp [scale,step,Prod.ext_iff] <;> grind

theorem run_scale (s w : Word) (D : Int) (p : Col) :
    run s w (scale D p) = scale D (run s w p) := by
  induction s generalizing w p with
  | nil => rfl
  | cons a s ih => rw [run, step_scale, ih, run]

/-- Inverting one step costs at most one bit of depth. -/
theorem depth_step (s c : Bool) {D : Int} {p : Col} (h : Div (2*D) (step s c p)) :
    Div D p := by
  have undo (a x y : Int) (ha : a=2 ∨ a= -2)
      (h1 : 2*D ∣ a*x+y) (h2 : 2*D ∣ y) : D ∣ x ∧ D ∣ y := by
    have hx : 2*D ∣ a*x := by simpa using Int.dvd_sub h1 h2
    refine ⟨?_, Int.dvd_trans (Int.dvd_mul_left 2 D) h2⟩
    apply Int.dvd_of_mul_dvd_mul_left (by decide : (2:Int) ≠ 0)
    rcases ha with h | h
    · rw [h] at hx
      exact hx
    · rw [h, Int.neg_mul, Int.dvd_neg] at hx
      exact hx
  let a : Int := if s then -2 else 2
  have ha : a = 2 ∨ a = -2 := by cases s <;> simp [a]
  cases c
  · exact undo a p.1 p.2 ha h.1 h.2
  · exact (undo a p.2 p.1 ha (by rw [Int.add_comm]; exact h.2) h.1).symm

/-- Starting with any representative at time j, the actual prefix product
annihilates that representative modulo the common denominator. -/
theorem prefix_zero {N : Int} {s w : Word} {j : Nat} {Y : Nat → Col} {p : Col}
    (hs : j ≤ s.length) (hw : j ≤ w.length)
    (h : Traj N s w j Y) (hp : Cong N p (Y j)) :
    Div N (run (s.take j).reverse (w.take j) p) := by
  induction j generalizing p with
  | zero =>
    simp only [List.take_zero, List.reverse_nil, run]
    exact div_of_cong (Int.dvd_refl _) hp h.1
  | succ i ih =>
    have hi : i < s.length := hs
    have hw' : i < w.length := hw
    have tr := h.2 i (by omega)
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hw'] at tr
    rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hw']
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,run,
      List.dropLast_concat,List.getLast?_concat,Option.getD_some]
    apply ih (by omega) (by omega) ⟨h.1, fun k hk => h.2 k (by omega)⟩
    exact cong_trans (step_cong _ _ hp) tr

theorem shallow_preimage {D : Int} {W : Nat} {s w : Word} {j : Nat} {Y : Nat → Col}
    (h : Traj (period D W) s w j Y)
    (hprev : ∀ i, i < j → Div (2*D) (Y i)) : Div D (Y j) := by
  cases j with
  | zero =>
    have dv : D ∣ period D W := Int.dvd_mul_right _ _
    exact ⟨Int.dvd_trans dv h.1.1,Int.dvd_trans dv h.1.2⟩
  | succ i =>
    have tr := h.2 i (Nat.lt_succ_self _)
    exact depth_step _ _ (div_of_cong (twice_dvd_period D W) tr (hprev i (Nat.lt_succ_self _)))

theorem div_as_scale {D : Int} {u : Col} (h : Div D u) :
    ∃ p : Col, u = scale D p := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  exact ⟨(x,y), Prod.ext hx hy⟩

theorem nonshallow_primitive {D : Int} {p : Col} (h : ¬Div (2*D) (scale D p)) :
    p.1%2 = 1 ∨ p.2%2 = 1 := by
  by_cases hx : p.1%2 = 1
  · exact Or.inl hx
  by_cases hy : p.2%2 = 1
  · exact Or.inr hy
  exfalso
  apply h
  rw [Int.mul_comm 2 D]
  exact ⟨Int.mul_dvd_mul_left D (Int.dvd_of_emod_eq_zero (by omega)),
         Int.mul_dvd_mul_left D (Int.dvd_of_emod_eq_zero (by omega))⟩

theorem close_of_lift {D : Int} {x p : Col}
    (h : -D < 4*(x.1-(scale D p).1) ∧ 4*(x.1-(scale D p).1) < D ∧
         -D < 4*(x.2-(scale D p).2) ∧ 4*(x.2-(scale D p).2) < D) :
    close D x p := by
  unfold close
  simp only [scale] at h
  grind

theorem near_shallow {D : Int} {W : Nat} {x y : Col} (h : Near D W x y)
    (hy : Div (2*D) y) : ∃ q : Col, close D x (twice q) := by
  obtain ⟨u,hc,ht⟩ := h
  obtain ⟨q,hq⟩ := div_as_scale (div_of_cong (twice_dvd_period D W) hc hy)
  have heq : u = scale D (twice q) := by
    rw [hq]
    simp only [scale,twice,Prod.ext_iff]
    grind
  rw [heq] at ht
  exact ⟨q,close_of_lift ht⟩

/-- A lifted point of exact depth W+1 certifies a primitive hit on the
actual j-bit prefix. No hypothesis concerning the prefix norm is needed. -/
theorem primitive_hit {D : Int} (pos : D > 0) {W : Nat} {s w : Word}
    {j : Nat} {Y : Nat → Col} {x : Col}
    (hs : j ≤ s.length) (hw : j ≤ w.length)
    (ht : Traj (period D W) s w j Y)
    (hd : Div D (Y j)) (hn : ¬ Div (2*D) (Y j))
    (hx : Near D W x (Y j)) :
    ∃ p : Col, (p.1%2=1 ∨ p.2%2=1) ∧ hit (s.take j) (W+1) p (w.take j) ∧
      close D x p := by
  obtain ⟨u,hc,hu⟩ := hx
  have dvd : D ∣ period D W := Int.dvd_mul_right _ _
  obtain ⟨p,rfl⟩ := div_as_scale (div_of_cong dvd hc hd)
  have hp : ¬ Div (2*D) (scale D p) :=
    fun h => hn (div_back (twice_dvd_period D W) hc h)
  refine ⟨p, nonshallow_primitive hp, ?_, close_of_lift hu⟩
  have hz := prefix_zero hs hw ht hc
  rw [run_scale] at hz
  have h0 : D ≠ 0 := by omega
  exact ⟨Int.dvd_of_mul_dvd_mul_left h0 hz.1, Int.dvd_of_mul_dvd_mul_left h0 hz.2⟩

theorem crossing_event {D : Int} (pos : D > 0) {a b W : Nat} {s w : Word}
    {X : Obs} (hb : b ≤ s.length) (hw : w.length = s.length)
    (h : crossing D a b W s X w) : event D a b W s X w := by
  obtain ⟨j,Y,haj,hjb,ht,hl,hn,hx⟩ := h
  obtain ⟨p,hp,hh,hc⟩ := primitive_hit pos (by omega : j ≤ s.length)
    (by omega : j ≤ w.length) ht (shallow_preimage ht hl) hn (hx j haj (Nat.le_refl _))
  refine ⟨j,p,haj,hjb,hp,hh,hc,?_⟩
  intro i hai hij
  exact near_shallow (hx i hai (by omega)) (hl i hij)

/-- One cost per run, regardless of its length. Singleton runs are allowed. -/
theorem crossing_bound (D : Int) (pos : D > 0) (a b W : Nat) (s : Word)
    (hb : b ≤ s.length) (X : Obs) (hd : doubles D a b s.length X) :
    2^(W+1) * count s.length (crossing D a b W s X) ≤ 2^s.length := by
  apply Nat.le_trans _ (run_bound D pos a b W s hb X hd)
  apply Nat.mul_le_mul_left
  apply count_mono
  exact fun _ hw he => crossing_event pos hb hw he

theorem final_event {D : Int} (pos : D > 0) {W : Nat} {s w : Word} {X : Obs}
    (hw : w.length = s.length) (h : finalEvent D W s X w) :
    event D s.length s.length W s X w := by
  obtain ⟨Y,ht,hd,hn,hx⟩ := h
  obtain ⟨p,hp,hh,hc⟩ := primitive_hit pos (Nat.le_refl _) (by omega) ht hd hn hx
  exact ⟨s.length,p,Nat.le_refl _,Nat.le_refl _,hp,hh,hc,fun _ ha hb => by omega⟩

/-- Terminal level W+1 costs 2^(-W-1) without constraining earlier levels. -/
theorem final_bound (D : Int) (pos : D > 0) (W : Nat) (s : Word) (X : Obs) :
    2^(W+1) * count s.length (finalEvent D W s X) ≤ 2^s.length := by
  have hd : doubles D s.length s.length s.length X := by
    intro _ _ _ _ _ ha hb
    omega
  apply Nat.le_trans _ (run_bound D pos _ _ W s (Nat.le_refl _) X hd)
  apply Nat.mul_le_mul_left
  apply count_mono
  exact fun _ hw he => final_event pos hw he

end TMCrossing
