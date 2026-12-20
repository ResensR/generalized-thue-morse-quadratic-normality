import Std

/-!
Direction separation for the row and column actions on integer pairs.
Each letter is (negative, right), with right=false for A and true for B.
Both recursions apply the tail first. For G = M₁ ··· Mₙ, list the factors
as w = [M₁, …, Mₙ]. Then cols w p computes G p, while rows w.reverse p
computes p G. This reversal is essential when reading the terminal bits.

An integer determinant divisible by 2^e represents equal directions
modulo 2^e whenever both row sums (or both column denominators) are odd.
All results have arbitrary word length. There is no finite enumeration.
-/
namespace TMGeometry

abbrev Point := Int × Int
abbrev Word := List (Bool × Bool)

def det (p q : Point) : Int := p.1*q.2 - p.2*q.1
def coeff (negative : Bool) : Int := if negative then -2 else 2

def rowStep (neg right : Bool) (p : Point) : Point :=
  if right then (p.1 + p.2, coeff neg * p.2)
  else (coeff neg * p.1, p.1 + p.2)

def rows : Word → Point → Point
  | [], p => p
  | (s,c)::w, p => rowStep s c (rows w p)

def mixed (p : Point) : Prop := (p.1+p.2)%2 = 1

theorem row_mixed (w : Word) (p : Point) (hp : mixed p) :
    mixed (rows w p) := by
  induction w with
  | nil => exact hp
  | cons head w ih =>
    obtain ⟨s,c⟩ := head
    unfold mixed at *
    cases s <;> cases c <;> simp [rows, rowStep, coeff] <;> omega

private theorem cancelStep {n : Nat} {x : Int} (s : Bool)
    (h : (2:Int)^(n+1) ∣ coeff s * x) : (2:Int)^n ∣ x := by
  obtain ⟨k, hk⟩ := h
  rw [Int.pow_succ] at hk
  cases s
  · exact ⟨k, by simp [coeff] at hk; grind⟩
  · exact ⟨-k, by simp [coeff] at hk; grind⟩

private theorem even_of_power {n : Nat} {x : Int}
    (h : (2:Int)^(n+1) ∣ x) : 2 ∣ x := by
  rw [Int.pow_succ] at h
  exact Int.dvd_trans (Int.dvd_mul_left _ _) h

private theorem row_det (p q : Point) (s c : Bool) :
    det (rowStep s c p) (rowStep s c q) = coeff s * det p q := by
  cases c <;> simp [det, rowStep] <;> grind

private theorem row_choice {p q : Point} (hp : mixed p) (hq : mixed q)
    (s c d : Bool) (h : 2 ∣ det (rowStep s c p) (rowStep s d q)) :
    c = d := by
  unfold mixed at hp hq
  have h1 : p.1+p.2 = 2*((p.1+p.2)/2)+1 := by omega
  have h2 : q.1+q.2 = 2*((q.1+q.2)/2)+1 := by omega
  have oh : ¬ 2 ∣ (p.1+p.2)*(q.1+q.2) := by
    rw [h1,h2]
    generalize (p.1+p.2)/2 = x
    generalize (q.1+q.2)/2 = y
    rw [show (2*x+1)*(2*y+1) = 2*(2*x*y+x+y)+1 by grind]
    omega
  obtain ⟨k,hk⟩ := h
  cases c <;> cases d
  · rfl
  · exfalso
    apply oh
    exact ⟨2*p.1*q.2-k, by cases s <;> simp [det,rowStep,coeff] at hk <;> grind⟩
  · exfalso
    apply oh
    exact ⟨k+2*p.2*q.1, by cases s <;> simp [det,rowStep,coeff] at hk <;> grind⟩
  · rfl

/-- Section 4.3: at every depth the row direction determines all the
branches, even when the mixed input row is allowed to vary. -/
theorem row_separation (w u : Word) (p q : Point)
    (hp : mixed p) (hq : mixed q) (signs : w.map Prod.fst = u.map Prod.fst)
    (h : (2:Int)^w.length ∣ det (rows w p) (rows u q)) : w = u := by
  induction w generalizing u with
  | nil => cases u <;> simp_all
  | cons head w ih =>
    obtain ⟨s,c⟩ := head
    cases u with
    | nil => simp at signs
    | cons head u =>
      obtain ⟨t,d⟩ := head
      simp only [List.map_cons,List.cons.injEq] at signs
      obtain ⟨rfl,signs⟩ := signs
      simp only [List.length_cons, rows] at h
      have he := row_choice (row_mixed w p hp) (row_mixed u q hq) s c d
        (even_of_power h)
      subst d
      rw [row_det] at h
      rw [ih u signs (cancelStep s h)]


/-- Low bit first. The low bit is the innermost matrix and the final
operation on the row. Signs are listed from inner to outer here. -/
def block : List Bool → Int → Word
  | [], _ => []
  | s :: w, i => (s, decide (i%2=1)) :: block w (i/2)

/-- At every resolved depth the determinant reads off congruence of
block numbers. The two starting rows need not be the same. -/
theorem block_congruence (w : List Bool) (i j : Int) (p q : Point)
    (hp : mixed p) (hq : mixed q) (t : Nat) (ht : t ≤ w.length) :
    (2:Int)^t ∣ det (rows (block w i) p) (rows (block w j) q) ↔
    (2:Int)^t ∣ i-j := by
  induction t generalizing w i j with
  | zero => simp
  | succ t ih =>
    cases w with
    | nil => simp at ht
    | cons s w =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at ht
      simp only [block,rows]
      let u := rows (block w (i/2)) p
      let v := rows (block w (j/2)) q
      have hu : mixed u := row_mixed _ _ hp
      have hv : mixed v := row_mixed _ _ hq
      have eq := ih w (i/2) (j/2) ht
      constructor
      · intro h
        have hc := row_choice hu hv s _ _ (even_of_power h)
        rw [hc, row_det] at h
        obtain ⟨k,hk⟩ := eq.mp (cancelStep s h)
        have e : i%2=j%2 := by simp at hc; omega
        refine ⟨k, ?_⟩
        rw [Int.pow_succ, Int.mul_right_comm]
        omega
      · intro h
        have h2 := even_of_power h
        have hc : decide (i%2=1) = decide (j%2=1) := by
          simp; omega
        rw [hc, row_det]
        obtain ⟨k,hk⟩ := h
        rw [Int.pow_succ, Int.mul_right_comm] at hk
        have hh := eq.mpr ⟨k, by omega⟩
        obtain ⟨l,hl⟩ := hh
        rw [hl, Int.pow_succ]
        cases s
        · exact ⟨l, by simp [coeff]; grind⟩
        · exact ⟨-l, by simp [coeff]; grind⟩

theorem distinct_blocks (w : List Bool) (i j : Int) (p q : Point)
    (hp : mixed p) (hq : mixed q)
    (hne : ¬ (2:Int)^w.length ∣ i-j) :
    det (rows (block w i) p) (rows (block w j) q) ≠ 0 := by
  intro he
  apply hne
  rw [← block_congruence w i j p q hp hq w.length (Nat.le_refl _), he]
  exact ⟨0, by simp⟩

def colStep (neg right : Bool) (p : Point) : Point :=
  if right then (p.1, p.1 + coeff neg * p.2)
  else (coeff neg * p.1 + p.2, p.2)

def cols : Word → Point → Point
  | [], p => p
  | (s,c)::w, p => colStep s c (cols w p)

def oddPair (p : Point) : Prop := p.1 % 2 = 1 ∧ p.2 % 2 = 1

theorem col_odd (w : Word) (p : Point) (hp : oddPair p) :
    oddPair (cols w p) := by
  induction w with
  | nil => exact hp
  | cons head w ih =>
    obtain ⟨s,c⟩ := head
    unfold oddPair at *
    cases s <;> cases c <;> simp [cols, colStep, coeff] <;> omega

/-- The two signs must agree at each step. Only a negative position
with at least three letters strictly to its right may vary its branch. -/
def compatible : Word → Word → Prop
  | [], [] => True
  | (s,c)::w, (t,d)::u =>
      s = t ∧ (c = d ∨ (s = true ∧ 3 ≤ w.length)) ∧ compatible w u
  | _, _ => False

private theorem mod4 {w : Word} (p : Point) (hp : oddPair p) (hw : 1 ≤ w.length) :
    ((cols w p).1 - (cols w p).2) % 4 = 2 := by
  cases w with
  | nil => simp at hw
  | cons head w =>
    obtain ⟨s,c⟩ := head
    have ho := col_odd w p hp
    unfold oddPair at ho
    cases s <;> cases c <;> simp [cols, colStep, coeff] <;> omega

private theorem mod8 {w : Word} (p : Point) (hp : oddPair p) (hw : 1 ≤ w.length)
    (s c : Bool) :
    8 ∣ (colStep s c (cols w p)).1 -
      (1+3*coeff s)*(colStep s c (cols w p)).2 := by
  have ho := col_odd w p hp
  have h4 := mod4 p hp hw
  unfold oddPair at ho
  cases s <;> cases c <;> simp [colStep, coeff] <;> omega

private theorem sameResidue {x y : Point} {a : Int}
    (h1 : 8 ∣ x.1-a*x.2) (h2 : 8 ∣ y.1-a*y.2) :
    8 ∣ det x y := by
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj⟩ := h2
  exact ⟨i*y.2-j*x.2, by unfold det; grind⟩

private theorem det8 {w u : Word} (p q : Point) (hp : oddPair p) (hq : oddPair q)
    (ha : compatible w u) (hw : 2 ≤ w.length) : 8 ∣ det (cols w p) (cols u q) := by
  cases w with
  | nil => simp at hw
  | cons head w =>
    obtain ⟨s,c⟩ := head
    cases u with
    | nil => simp [compatible] at ha
    | cons head u =>
      obtain ⟨t,d⟩ := head
      simp only [compatible] at ha
      obtain ⟨rfl,_,hs⟩ := ha
      simp only [List.length_cons] at hw
      have hu : 1 ≤ u.length := by
        cases u with
        | nil => cases w <;> simp_all [compatible]
        | cons => simp
      exact sameResidue (mod8 p hp (by omega : 1 ≤ w.length) s c)
        (mod8 q hq hu s d)

private theorem col_det (p q : Point) (s c : Bool) :
    det (colStep s c p) (colStep s c q) = coeff s * det p q := by
  cases c <;> simp [det, colStep] <;> grind

private theorem neg_cross {p q : Point} (hp : (p.1 - p.2) % 4 = 2)
    (hq : (q.1 - q.2) % 4 = 2) (h : 8 ∣ det p q) :
    ¬ 16 ∣ det (colStep true false p) (colStep true true q) := by
  have eq : det (colStep true false p) (colStep true true q) =
      2 * (det p q - (p.1-p.2)*(q.1-q.2)) := by simp [det, colStep, coeff]; grind
  rw [eq]
  have h1 : p.1-p.2 = 4*((p.1-p.2)/4)+2 := by omega
  have h2 : q.1-q.2 = 4*((q.1-q.2)/4)+2 := by omega
  rw [h1,h2]
  generalize (p.1-p.2)/4 = x
  generalize (q.1-q.2)/4 = y
  rw [show (4*x+2)*(4*y+2) = 8*(2*x*y+x+y)+4 by grind]
  omega

private theorem mod16_of_power {n : Nat} {x : Int} (hn : 3 ≤ n)
    (h : (2:Int)^(n+1) ∣ x) : 16 ∣ x := by
  rw [show n+1 = 4+(n-3) by omega, Int.pow_add] at h
  exact Int.dvd_trans (Int.dvd_mul_right ((2:Int)^4) _) h

private theorem sameLength {w u : Word} (h : compatible w u) : w.length = u.length := by
  induction w generalizing u with
  | nil => cases u <;> simp_all [compatible]
  | cons head w ih =>
    cases u with
    | nil => simp [compatible] at h
    | cons head' u =>
      obtain ⟨s,c⟩ := head
      obtain ⟨t,d⟩ := head'
      simp only [compatible] at h
      simp [ih h.2.2]

/-- Appendix A.1: the projective direction of G(p) determines the choices
at every free negative position. Even the odd input p may vary. -/
theorem column_separation (w u : Word) (p q : Point) (hp : oddPair p) (hq : oddPair q)
    (ha : compatible w u)
    (h : (2:Int)^w.length ∣ det (cols w p) (cols u q)) : w = u := by
  induction w generalizing u with
  | nil => cases u <;> simp_all [compatible]
  | cons head w ih =>
    obtain ⟨s,c⟩ := head
    cases u with
    | nil => simp [compatible] at ha
    | cons head u =>
      obtain ⟨t,d⟩ := head
      simp only [compatible] at ha
      obtain ⟨rfl,hcd,hw⟩ := ha
      simp only [List.length_cons, cols] at h
      have he : c = d := by
        rcases hcd with hcd | ⟨rfl, hl⟩
        · exact hcd
        have hu := sameLength hw
        have hm := mod16_of_power hl h
        have h4 := mod4 p hp (by omega : 1 ≤ w.length)
        have k4 := mod4 q hq (by omega : 1 ≤ u.length)
        have h8 := det8 p q hp hq hw (by omega)
        cases c <;> cases d
        · rfl
        · exact False.elim (neg_cross h4 k4 h8 hm)
        · have swap (v z : Point) : det v z = -det z v := by unfold det; grind
          exfalso
          apply neg_cross k4 h4
          · rw [swap]
            omega
          · rw [swap]
            omega
        · rfl
      subst d
      rw [col_det] at h
      rw [ih u hw (cancelStep s h)]

end TMGeometry
