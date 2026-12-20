import TMBridge
/-!
Section 5.2, finite positive-run bound in common-denominator coordinates.
Positions are 1-based as in the manuscript. Observations are the coordinate
differences x_i multiplied by 2^(W+1) and then by a common positive integer D.
An observation at i sees only the suffix strictly after i. Since the chosen
scale 2^(W+1) is even, shifts of a representative change an observation by
a multiple of 2D. The only transition hypothesis needed within the run is
the doubling law on the *sum*, modulo 2D. No scalar selector is assumed.

The conclusion applies to the event of an approximate primitive hit with
all earlier observations near even pairs. On a good first crossing,
(10) gives error at most 3/16 in each scaled coordinate, below 1/4.
Derivation of (10) itself is not part of this module.
-/
namespace TMPositiveRun
open TMSelector TMKernel TMBridge

abbrev Obs := Nat → Word → Col
def atPos (X : Obs) (x z : Word) (i : Nat) := X i (x.drop i ++ z)
def sum (p : Col) := p.1 + p.2

def doubles (D : Int) (a b n : Nat) (X : Obs) : Prop :=
  ∀ x z : Word, x.length = b → z.length = n-b →
    ∀ i, a ≤ i → i < b → ∃ t : Int,
      sum (atPos X x z i) = 2*sum (atPos X x z (i+1)) + 2*D*t

theorem liftSum {D : Int} {a b n : Nat} {X : Obs} (hd : doubles D a b n X)
    {x z : Word} (hx : x.length = b) (hz : z.length = n-b)
    (i : Nat) (ha : a ≤ i) (hb : i ≤ b) :
    ∃ t : Int, (2:Int)^(b-i)*sum (X b z) =
      sum (atPos X x z i) + 2*D*t := by
  suffices H : ∀ k j : Nat, a ≤ j → j+k=b →
      ∃ t : Int, (2:Int)^k*sum (X b z) =
        sum (atPos X x z j) + 2*D*t from H (b-i) i ha (by omega)
  intro k
  induction k with
  | zero =>
    intro j _ he
    have hj : j=b := by omega
    have hempty : x.drop b = [] := by rw [← hx]; simp
    exact ⟨0, by simp [hj,atPos,hempty]⟩
  | succ k ih =>
    intro j hj h
    obtain ⟨u,hu⟩ := ih (j+1) (by omega) (by omega)
    obtain ⟨v,hv⟩ := hd x z hx hz j hj (by omega)
    refine ⟨2*u-v, ?_⟩
    rw [Int.pow_succ,hv]
    grind

def close (D : Int) (c p : Col) : Prop :=
  -D < 4*c.1 - 4*D*p.1 ∧ 4*c.1 - 4*D*p.1 < D ∧
  -D < 4*c.2 - 4*D*p.2 ∧ 4*c.2 - 4*D*p.2 < D

theorem sum_near {D : Int} (pos : D > 0) {c p : Col} {y u : Int}
    (h : close D c p) (hy : y = sum c + 2*D*u) :
    near ⟨y,D,pos⟩ (sum p + 2*u) := by
  unfold close at h
  simp only [near, sum] at *
  grind

def event (D : Int) (a b W : Nat) (s : Word) (X : Obs) (w : Word) : Prop :=
  ∃ (j : Nat) (p : Col), a ≤ j ∧ j ≤ b ∧
    (p.1%2 = 1 ∨ p.2%2 = 1) ∧
    hit (s.take j) (W+1) p (w.take j) ∧
    close D (X j (w.drop j)) p ∧
    ∀ i, a ≤ i → i < j → ∃ q, close D (X i (w.drop i)) (twice q)

theorem run_bound (D : Int) (pos : D > 0) (a b W : Nat) (s : Word)
    (hb : b ≤ s.length) (X : Obs) (hd : doubles D a b s.length X) :
    2^(W+1) * count s.length (event D a b W s X) ≤ 2^s.length := by
  let scalar : Word → Nat → Fraction :=
    fun z i => ⟨(2:Int)^(b-i)*sum (X b z),D,pos⟩
  let coord : Nat → Word → Fraction × Fraction :=
    fun i t => (⟨(X i t).1,D,pos⟩, ⟨(X i t).2,D,pos⟩)
  apply block_bound s a b W hb _ scalar coord
  intro x z hx hz he
  obtain ⟨j,p,haj,hjb,hp,hh,hu,hi⟩ := he
  have hle : j ≤ x.length := by omega
  rw [List.take_append_of_le_length hle] at hh
  rw [List.drop_append_of_le_length hle] at hu
  change close D (atPos X x z j) p at hu
  obtain ⟨u,heq⟩ := liftSum hd hx hz j haj hjb
  refine ⟨j,p,haj,hjb,hp,hh,?_,?_,⟨u,sum_near pos hu heq⟩,?_⟩
  · simp only [coord,near]
    unfold close at hu
    unfold atPos at hu
    grind
  · simp only [coord,near]
    unfold close at hu
    unfold atPos at hu
    grind
  · intro i hai hij
    obtain ⟨q,hq⟩ := hi i hai hij
    rw [List.drop_append_of_le_length (by omega : i ≤ x.length)] at hq
    change close D (atPos X x z i) (twice q) at hq
    obtain ⟨t,ht⟩ := liftSum hd hx hz i hai (by omega)
    refine ⟨q.1+q.2+t, ?_⟩
    rw [show 2*(q.1+q.2+t) = sum (twice q)+2*t by simp [sum,twice]; omega]
    exact sum_near pos hq ht

end TMPositiveRun
