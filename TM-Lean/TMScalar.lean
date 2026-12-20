import Std

/-!
Section 4.3: the vertical return map, and its exact order at finite depth.
Signs are in time order; true denotes -2, false denotes +2.
All congruences are expressed as integer divisibility.
-/
namespace TMScalar

abbrev Row := Int × Int

def coeff (neg : Bool) : Int := if neg then -2 else 2

def branchA (s : Bool) (p : Row) : Row := (coeff s*p.1, p.1+p.2)
def branchB (s : Bool) (p : Row) : Row := (p.1+p.2, coeff s*p.2)

def runA : List Bool → Row → Row
  | [], p => p
  | s::w, p => runA w (branchA s p)

/-- Prefix-product sum of the coefficients, starting at the empty product,
omitting the last (full-length) product. -/
def series : List Bool → Int
  | [] => 0
  | s::w => 1 + coeff s * series w

def scalar (s : Bool) (w : List Bool) : Int := coeff s + series w

def window (s : Bool) (w : List Bool) (p : Row) : Row :=
  runA w (branchB s p)

private theorem pow_dvd (m n : Nat) (h : m ≤ n) : (2:Int)^m ∣ 2^n := by
  exact ⟨2^(n-m), by rw [← Int.pow_add, Nat.add_sub_of_le h]⟩

private theorem runA_factored (w : List Bool) (p : Row) :
    (∃ k : Int, (runA w p).1 = 2^w.length * k * p.1) ∧
    (runA w p).2 = p.2 + series w * p.1 := by
  induction w generalizing p with
  | nil => exact ⟨⟨1, by simp [runA]⟩, by simp [runA,series]⟩
  | cons s w ih =>
    obtain ⟨⟨k,hx⟩,hy⟩ := ih (branchA s p)
    simp only [runA, hx, hy, List.length_cons, Int.pow_succ]
    constructor
    · cases s
      · exact ⟨k, by simp [branchA,coeff]; grind⟩
      · exact ⟨-k, by simp [branchA,coeff]; grind⟩
    · simp [branchA,series]
      grind

theorem runA_formula (w : List Bool) (p : Row) :
    (2:Int)^w.length ∣ (runA w p).1 ∧
    (runA w p).2 = p.2 + series w * p.1 := by
  obtain ⟨⟨k,hx⟩,hy⟩ := runA_factored w p
  exact ⟨⟨k*p.1, by rw [hx,Int.mul_assoc]⟩,hy⟩

theorem window_formula (s : Bool) (w : List Bool) (u : Int) :
    (2:Int)^w.length ∣ (window s w (0,u)).1 ∧
    (window s w (0,u)).2 = scalar s w * u := by
  unfold window
  obtain ⟨hx,hy⟩ := runA_formula w (branchB s (0,u))
  exact ⟨hx, by rw [hy]; simp [branchB, scalar]; grind⟩

/-- x-1 has exact 2-adic valuation d. -/
def Exact (x : Int) (d : Nat) : Prop :=
  ∃ t : Int, x - 1 = 2^d * (2*t+1)

private theorem seriesOdd (w : List Bool) (h : 1 ≤ w.length) : series w % 2 = 1 := by
  cases w with
  | nil => simp at h
  | cons s w => cases s <;> simp [series, coeff] <;> omega

private theorem exact2 {x : Int} (h : x % 8 = 5) : Exact x 2 :=
  ⟨x/8, by omega⟩

private theorem exact3 {x : Int} (h : x % 16 = 9) : Exact x 3 :=
  ⟨x/16, by omega⟩

theorem minus_plus (v : List Bool) (hv : 2 ≤ v.length) :
    scalar true (false::v) % 8 = 5 ∧ Exact (scalar true (false::v)) 2 := by
  cases v with
  | nil => simp at hv
  | cons s v =>
    simp only [List.length_cons] at hv
    have ho := seriesOdd v (by omega)
    refine (fun h => And.intro h (exact2 h)) ?_
    cases s <;> simp [scalar, coeff, series] <;> omega

theorem triple_minus (v : List Bool) (hv : 2 ≤ v.length) :
    scalar true (true::true::v) % 16 = 9 ∧ Exact (scalar true (true::true::v)) 3 := by
  cases v with
  | nil => simp at hv
  | cons s v =>
    simp only [List.length_cons] at hv
    have ho := seriesOdd v (by omega)
    refine (fun h => And.intro h (exact3 h)) ?_
    cases s <;> simp [scalar, coeff, series] <;> omega

/-- Squaring increases the valuation by exactly one for d ≥ 2. -/
theorem Exact.square {x : Int} {d : Nat} (hx : Exact x d) (hd : 2 ≤ d) :
    Exact (x^2) (d+1) := by
  obtain ⟨t,ht⟩ := hx
  obtain ⟨m,hm⟩ := pow_dvd 2 d hd
  have eq : x = 1 + 2^d * (2*t+1) := by omega
  refine ⟨t + m * (2*t+1)^2, ?_⟩
  rw [Int.pow_succ, eq, hm]
  grind

private theorem powOne {a m : Int} (ha : m ∣ a-1) (n : Nat) : m ∣ a^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk⟩ := ha
    exact ⟨j*a + k, by rw [Int.pow_succ]; grind⟩

private theorem Exact.not_more {x : Int} {d : Nat} (hx : Exact x d) :
    ¬ (2:Int)^(d+1) ∣ x-1 := by
  obtain ⟨t,ht⟩ := hx
  rintro ⟨k,hk⟩
  rw [ht, Int.pow_succ, Int.mul_assoc] at hk
  have hh := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int) ≠ 0)) hk
  omega

private theorem Exact.even {x : Int} {d : Nat} (hx : Exact x d) (hd : 2 ≤ d)
    (n : Nat) (h : (2:Int)^(d+1) ∣ x^n-1) : 2 ∣ n := by
  apply Classical.byContradiction
  intro hodd
  have hn : n = 2*(n/2)+1 := by omega
  obtain ⟨t,ht⟩ := hx.square hd
  have h0 : (2:Int)^(d+1) ∣ x^2-1 := ⟨2*t+1,ht⟩
  obtain ⟨i,hi⟩ := powOne h0 (n/2)
  obtain ⟨j,hj⟩ := h
  rw [hn,Int.pow_succ,Int.pow_mul] at hj
  apply hx.not_more
  exact ⟨j-i*x, by grind⟩

/-- Exact order theorem, including odd exponents and their multiples.
The threshold is sharp: powers congruent to 1 are exactly the multiples
of the period 2^k. -/
theorem order_iff {x : Int} {d : Nat} (hx : Exact x d) (hd : 2 ≤ d)
    (k n : Nat) :
    (2:Int)^(d+k) ∣ x^n-1 ↔ (2:Nat)^k ∣ n := by
  induction k generalizing d x n with
  | zero =>
    obtain ⟨t,ht⟩ := hx
    have h0 : (2:Int)^d ∣ x-1 := ⟨2*t+1,ht⟩
    simp [powOne h0 n]
  | succ k ih =>
    have eq : d + (k+1) = (d+1) + k := by omega
    have even : (2:Int)^(d+(k+1)) ∣ x^n-1 → 2 ∣ n :=
      fun h => hx.even hd n (Int.dvd_trans (pow_dvd _ _ (by omega)) h)
    by_cases hn : 2 ∣ n
    · obtain ⟨j,rfl⟩ := hn
      rw [Int.pow_mul, eq, ih (hx.square hd) (by omega) j, Nat.pow_succ',
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    · have notLeft : ¬ (2:Int)^(d+(k+1)) ∣ x^n-1 := fun h => hn (even h)
      have notRight : ¬ (2:Nat)^(k+1) ∣ n := by
        rw [Nat.pow_succ']
        exact fun h => hn (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)
      simp [notLeft,notRight]

def good : List Bool → Prop
  | false::_ => True
  | true::true::_ => True
  | _ => False

/-- The first B has negative sign, then follow the signs in w using A.
The patterns (-,+) and (-,-,-) realize valuations 2 and 3. -/
theorem scalar_exact (w : List Bool) (hw : 4 ≤ w.length) (hg : good w) :
    Exact (scalar true w) 2 ∨ Exact (scalar true w) 3 := by
  cases w with
  | nil => simp at hw
  | cons s w =>
    simp only [List.length_cons] at hw
    cases s
    · exact Or.inl (minus_plus w (by omega)).2
    · cases w with
      | nil => simp [good] at hg
      | cons s w =>
        simp only [List.length_cons] at hw
        cases s
        · simp [good] at hg
        · exact Or.inr (triple_minus w (by omega)).2

theorem scalar_order (w : List Bool) (e : Nat) (he : 4 ≤ e) (hw : e ≤ w.length)
    (hg : good w) :
    ∃ d : Nat, (d = 2 ∨ d = 3) ∧
      ∀ n : Nat, (2:Int)^e ∣ (scalar true w)^n-1 ↔ (2:Nat)^(e-d) ∣ n := by
  rcases scalar_exact w (by omega) hg with h | h
  · refine ⟨2,Or.inl rfl,fun n => ?_⟩
    have H := order_iff h (by decide) (e-2) n
    rwa [Nat.add_sub_of_le (by omega : 2 ≤ e)] at H
  · refine ⟨3,Or.inr rfl,fun n => ?_⟩
    have H := order_iff h (by decide) (e-3) n
    rwa [Nat.add_sub_of_le (by omega : 3 ≤ e)] at H

private theorem odd_cancel (u x : Int) (hu : u % 2 = 1) (e : Nat)
    (h : (2:Int)^e ∣ u*x) : (2:Int)^e ∣ x := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    have he : 2 ∣ u*x := Int.dvd_trans (pow_dvd 1 (e+1) (by omega)) h
    rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod, hu] at he
    have hx : 2 ∣ x := by omega
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨k,hk⟩ := h
    rw [Int.pow_succ] at hk
    obtain ⟨i,hi⟩ := ih t ⟨k, by grind⟩
    exact ⟨i, by rw [Int.pow_succ,hi]; grind⟩

private theorem odd_pow (x : Int) (hx : x % 2 = 1) (i : Nat) :
    x^i % 2 = 1 := by
  induction i with
  | zero => simp
  | succ i hi => rw [Int.pow_succ, Int.mul_emod, hx, hi]; decide

/-- Distinct exponents in [0,2^(e-3)) give distinct vertical coordinates
for every odd starting scalar. -/
theorem scalar_separation (w : List Bool) (e i j : Nat) (u : Int)
    (he : 4 ≤ e) (hw : e ≤ w.length) (hg : good w) (hu : u % 2 = 1)
    (hij : i < j) (hj : j < 2^(e-3)) :
    ¬ (2:Int)^e ∣ (scalar true w)^j*u - (scalar true w)^i*u := by
  intro h
  have ho : scalar true w % 2 = 1 := by
    have h1 := seriesOdd w (by omega)
    simp [scalar, coeff]
    omega
  obtain ⟨d,hd,hord⟩ := scalar_order w e he hw hg
  let x := scalar true w
  have hf : x^j*u-x^i*u = u*(x^i*(x^(j-i)-1)) := by
    have hh : x^i * x^(j-i) = x^j := by rw [← Int.pow_add,Nat.add_sub_of_le (by omega)]
    grind
  rw [hf] at h
  have ha := odd_cancel u _ hu e h
  have hb := odd_cancel (x^i) _ (odd_pow x ho i) e ha
  have hc := (hord (j-i)).mp hb
  have hf3 := Nat.pow_dvd_pow 2 (by omega : e-3 ≤ e-d)
  have := Nat.le_of_dvd (by omega : 0 < j-i) (Nat.dvd_trans hf3 hc)
  omega

/-- Vertical axis modulo 2^e. -/
def axis (e : Nat) (p : Row) (u : Int) : Prop :=
  (2:Int)^e ∣ p.1 ∧ (2:Int)^e ∣ p.2-u

theorem reset (w : List Bool) (e : Nat) (he : 1 ≤ e) (hw : e ≤ w.length)
    (p : Row) (hp : (p.1+p.2)%2 = 1) :
    ∃ u : Int, u % 2 = 1 ∧ axis e (runA w p) u := by
  obtain ⟨hx,hy⟩ := runA_formula w p
  refine ⟨(runA w p).2, ?_, Int.dvd_trans (pow_dvd _ _ hw) hx, by simp⟩
  have hs := seriesOdd w (by omega)
  rw [hy, Int.add_emod, Int.mul_emod, hs]
  omega

theorem skip_window {p : Row} {u : Int} {e : Nat}
    (ha : axis e p u) (w : List Bool) (hw : e ≤ w.length) :
    axis e (runA w p) u := by
  obtain ⟨hx,hy⟩ := runA_formula w p
  refine ⟨Int.dvd_trans (pow_dvd _ _ hw) hx, ?_⟩
  rw [hy]
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ha
  exact ⟨j+series w*i, by grind⟩

theorem apply_window {p : Row} {u x : Int} {e : Nat}
    (ha : axis e p u) (w : List Bool) (hw : e ≤ w.length)
    (hs : (2:Int)^e ∣ scalar true w - x) :
    axis e (window true w p) (x*u) := by
  obtain ⟨hx,hy⟩ := runA_formula w (branchB true p)
  unfold window
  refine ⟨Int.dvd_trans (pow_dvd _ _ hw) hx, ?_⟩
  rw [hy]
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ha
  obtain ⟨k,hk⟩ := hs
  refine ⟨series w*i + scalar true w*j + k*u, ?_⟩
  simp only [scalar,branchB] at *
  grind

/-- A slot is one initial negative sign followed by the specified tail.
Run B in exactly the first n slots, all other choices being A. -/
def play : Nat → List (List Bool) → Row → Row
  | _, [], p => p
  | 0, w::ws, p => play 0 ws (runA (true::w) p)
  | n+1, w::ws, p => play n ws (window true w p)

def slots (e : Nat) (x : Int) (ws : List (List Bool)) : Prop :=
  ∀ w ∈ ws, e ≤ w.length ∧ (2:Int)^e ∣ scalar true w - x

/-- Window lengths and full tails may differ: only their scalar residues
must agree. In particular padding with extra A steps is allowed. -/
theorem play_axis {p : Row} {u x : Int} {e n : Nat} {ws : List (List Bool)}
    (ha : axis e p u) (hw : slots e x ws) (hn : n ≤ ws.length) :
    axis e (play n ws p) (x^n*u) := by
  induction ws generalizing n p u with
  | nil =>
    have he : n = 0 := by simpa using hn
    subst n
    simpa [play] using ha
  | cons w ws ih =>
    have hh := hw w (by simp)
    have ht : slots e x ws := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    simp only [List.length_cons] at hn
    cases n with
    | zero =>
      have hs := skip_window ha (true::w) (by simp only [List.length_cons]; omega)
      exact ih hs ht (Nat.zero_le _)
    | succ n =>
      have hs := apply_window ha w hh.1 hh.2
      rw [play, Int.pow_succ, Int.mul_assoc]
      exact ih hs ht (by omega)

/-- At a fixed total time, the first 2^(e-3) choices of the number of
active slots give distinct vertical residues. The reference tail w may
be any good one sharing the common scalar residue. -/
theorem play_separation {p : Row} {u : Int} {e i j : Nat} {ws : List (List Bool)}
    (w : List Bool) (he : 4 ≤ e) (hw : e ≤ w.length) (hg : good w)
    (hu : u % 2 = 1) (ha : axis e p u) (hs : slots e (scalar true w) ws)
    (hij : i < j) (hj : j < 2^(e-3)) (hlen : j ≤ ws.length) :
    (play i ws p).2 % 2^e ≠ (play j ws p).2 % 2^e := by
  intro heq
  have hi := (play_axis ha hs (by omega : i ≤ ws.length)).2
  have hj' := (play_axis ha hs hlen).2
  have heq' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
  apply scalar_separation w e i j u he hw hg hu hij hj
  have hsub := Int.dvd_iff_emod_eq_zero.mpr heq'
  obtain ⟨a,h1⟩ := hi
  obtain ⟨b,h2⟩ := hj'
  obtain ⟨c,h3⟩ := hsub
  exact ⟨a-b-c, by grind⟩

end TMScalar
