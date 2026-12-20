import TMLevels
import TMOrbit

/-!
# A common denominator for the entire collision argument

The raw data have positive denominator m. Multiply all integer numerators
and the denominator by K to obtain every grid used in the proof and enough
powers of two to run the inverse recursion. This change preserves the
actual observations and both numerical smallness hypotheses.
-/
namespace TMDilate
open TMSelector TMKernel TMPositiveRun TMCrossing TMLevels TMOrbit
open TMError (LocalBound norm add)

def K (s : Word) (V : Nat) : Nat := 2^(s.length + V + s.length + 1)
def D (s : Word) (V m k : Nat) : Nat := 2^(s.length + V + s.length - k) * m

def obs (s : Word) (V : Nat) (X : Obs) : Obs :=
  fun i w => TMError.scale (K s V) (X i w)

def errors (s : Word) (V : Nat) (δ : Nat → Col) : Nat → Col :=
  fun i => TMError.scale (K s V) (δ i)

theorem D_pos (s : Word) (V : Nat) {m : Nat} (hm : 0 < m) (k : Nat) :
    0 < (D s V m k : Int) := by
  have h : 0 < D s V m k := Nat.mul_pos (Nat.pow_pos (by decide)) hm
  omega

theorem grade_le (s : Word) (V : Nat) :
    grade V (16*V) s.length ≤ s.length + V + s.length := by
  unfold grade TMBudget.rise
  omega

private theorem K_factor (s : Word) (V k : Nat) (hk : k ≤ s.length + V + s.length) :
    K s V = 2^(s.length + V + s.length - k) * 2^(k+1) := by
  rw [K, ← Nat.pow_add]
  congr 1
  omega

theorem grid (s : Word) (V : Nat) {m : Nat} (hm : 0 < m) :
    Grid ((K s V : Int) * m) (D s V m) (grade V (16*V) s.length) := by
  refine ⟨fun k _ => D_pos s V hm k, ?_, ?_⟩
  · intro k hk
    have hk' := Nat.le_trans hk (grade_le s V)
    rw [period, D, K_factor s V k hk', Int.natCast_mul, Int.natCast_mul,
      Int.natCast_pow 2 (k+1)]
    change _ * (2:Int)^(k+1) = (_ * (2:Int)^(k+1)) * _
    ac_rfl
  · intro k hk
    have hk' := Nat.lt_of_lt_of_le hk (grade_le s V)
    have hx : s.length+V+s.length-k = s.length+V+s.length-(k+1)+1 := by omega
    unfold D
    rw [hx, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, Int.natCast_mul]
    rfl

theorem scale_div (s : Word) (V : Nat) (p : Col) :
    Div ((2:Int)^s.length) (TMError.scale (K s V) p) := by
  have h : (2:Int)^s.length ∣ (K s V : Int) := by
    have h' : 2^s.length ∣ K s V := Nat.pow_dvd_pow 2 (by omega)
    have := Int.ofNat_dvd.mpr h'
    simpa using this
  exact ⟨Int.dvd_mul_of_dvd_left h, Int.dvd_mul_of_dvd_left h⟩

private theorem scale_add (a : Int) (p q : Col) :
    add (TMError.scale a p) (TMError.scale a q) = TMError.scale a (add p q) := by
  simp [add, TMError.scale, Int.mul_add]

private theorem scale_cong (a : Int) {M : Int} {p q : Col} (h : Cong M p q) :
    Cong (a*M) (TMError.scale a p) (TMError.scale a q) := by
  unfold Cong TMError.scale
  simp only [← Int.mul_sub]
  exact ⟨Int.mul_dvd_mul_left a h.1, Int.mul_dvd_mul_left a h.2⟩

theorem dynamics {M : Int} {s w : Word} {X : Obs} {δ : Nat → Col}
    (V : Nat) (h : Dynamics M s w X δ) :
    Dynamics ((K s V : Int)*M) s w (obs s V X) (errors s V δ) := by
  intro i hi
  unfold observed obs errors
  rw [TMError.step_scale, scale_add]
  exact scale_cong _ (h i hi)

theorem local_bound {s w : Word} {δ : Nat → Col} {d : Nat}
    (V : Nat) (h : LocalBound (s.zip w) δ d) :
    LocalBound (s.zip w) (errors s V δ) (K s V * d) := by
  intro i hi
  rw [errors, TMError.norm_scale, Int.natAbs_natCast]
  have ht := Nat.mul_le_mul_left (K s V) (h i hi)
  cases hc : (s.zip w)[i].1 <;> rw [hc] at ht <;> simpa using ht

theorem zero {M : Int} {w : Word} {X : Obs} {e₀ : Col}
    (s : Word) (V : Nat) (h : Div M (add (observed X w 0) e₀)) :
    Div ((K s V : Int)*M)
      (add (observed (obs s V X) w 0) (TMError.scale (K s V) e₀)) := by
  unfold observed obs
  rw [scale_add]
  exact ⟨Int.mul_dvd_mul_left _ h.1, Int.mul_dvd_mul_left _ h.2⟩

private theorem cancel (s : Word) (V m k a x : Nat) (hk : k ≤ s.length+V+s.length) :
    2^a * (K s V * x) ≤ D s V m k ↔ 2^(k+(a+1)) * x ≤ m := by
  rw [K_factor s V k hk, D, show k+(a+1) = a+(k+1) by omega,
    Nat.pow_add 2 a (k+1), Nat.mul_assoc (2^a) (2^(k+1)),
    Nat.mul_assoc (2^(s.length+V+s.length-k)), Nat.mul_left_comm (2^a)]
  exact Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide))

theorem initial_iff (s : Word) (V m : Nat) (e₀ : Col) :
    8 * norm (TMError.scale (K s V) e₀) ≤ D s V m V ↔
    2^(V+4) * norm e₀ ≤ m := by
  rw [TMError.norm_scale, Int.natAbs_natCast]
  exact cancel s V m V 3 (norm e₀) (by omega)

theorem budget_iff (s : Word) (V m d : Nat) :
    let n := level s s.length
    16 * (n * (K s V * d)) ≤ D s V m (grade V (16*V) n) ↔
    2^(grade V (16*V) n + 5) * (n*d) ≤ m := by
  dsimp only
  rw [Nat.mul_left_comm (level s s.length)]
  exact cancel s V m _ 4 _ (Nat.le_trans (grade_mono V _ (level_le s s.length))
    (grade_le s V))

end TMDilate
