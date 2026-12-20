import TMLevels
/-! The stopping rule at all levels. No terminal drop of the threshold. -/
namespace TMTerminal
open TMSelector TMBudget TMPositiveRun TMCrossing TMKernel TMLevels

variable {N : Int} {D : Nat → Nat} {M : Nat}

theorem grid_scale (g : Grid N D M) {k l : Nat} (h : k ≤ l) (u : l ≤ M) :
    D k = 2^(l-k)*D l := by
  induction l with
  | zero => simp [show k=0 by omega]
  | succ l ih =>
    by_cases hl : k = l+1
    · simp [hl]
    have half := g.halve l (by omega)
    have he : D l = 2 * D (l+1) := by omega
    rw [ih (by omega) (by omega),he,show l+1-k=l-k+1 by omega,Nat.pow_succ,Nat.mul_assoc]

theorem shallow_increases (g : Grid N D M) {k l : Nat} (h : k ≤ l) (u : l ≤ M)
    {p : Col} (hp : Div (2*(D k : Int)) p) : Div (2*(D l : Int)) p := by
  have hd : 2*(D l : Int) ∣ 2*(D k : Int) := by
    rw [grid_scale g h u, Int.natCast_mul]
    exact ⟨((2^(l-k):Nat):Int),by grind⟩
  exact ⟨Int.dvd_trans hd hp.1,Int.dvd_trans hd hp.2⟩

theorem near_lower (g : Grid N D M) {k l : Nat} (h : k ≤ l) (u : l ≤ M)
    {x y : Col} (hy : Near (D l) l x y) : Near (D k) k x y := by
  have hl : D l ≤ D k := by
    rw [grid_scale g h u]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  obtain ⟨p,hp,hh⟩ := hy
  rw [g.den l u] at hp
  refine ⟨p,?_,by omega⟩
  rwa [g.den k (by omega)]

def terminal (s : Word) (D : Nat → Nat) (V : Nat) (X : Obs) : Ev :=
  fun w => ∃ r, r < s.length+1 ∧ finalEvent (D (V+r)) (V+r) s X w

def runaway (s : Word) (N : Int) (D : Nat → Nat) (V P : Nat) (X : Obs) : Ev :=
  fun w => ∃ t, t<s.length+1 ∧ atLevel s N D V P X t w

/-- The initial pair is close to a *fixed*, coarse grid at a fine radius.
The observation at s.length is deterministic and has empty suffix. -/
def clustered (s : Word) (D : Nat → Nat) (V P : Nat) (X : Obs) : Prop :=
  ∃ p, Div (2*(D V : Int)) p ∧
    Near (D (grade V P (level s s.length))) (grade V P (level s s.length))
      (X s.length []) p

theorem terminal_bound (s : Word) (D : Nat → Nat) (V : Nat) (X : Obs)
    (pos : ∀ k, 0 < (D k : Int)) :
    2^(V+1) * count s.length (terminal s D V X) ≤ 2*2^s.length := by
  apply dyadic_sum s.length (V+1) _ (s.length+1)
    (fun r => finalEvent (D (V+r)) (V+r) s X)
  intro r _
  rw [show V+1+r=V+r+1 by omega]
  exact final_bound _ (pos _) _ _ _

theorem split_orbit {s w : Word} {X : Obs} {V P : Nat}
    (g : Grid N D (grade V P s.length)) (hw : w.length=s.length)
    (Y : Nat → Col) (hy : Traj N s w s.length Y)
    (hn : ∀ i, i≤s.length → Near (D (grade V P (level s i))) (grade V P (level s i))
      (X i (w.drop i)) (Y i)) (far : ¬ clustered s D V P X) :
    runaway s N D V P X w ∨ terminal s D V X w := by
  let R := fun i => grade V P (level s i)
  let Q := fun i => ¬Div (2*(D (R i) : Int)) (Y i)
  have hu (i : Nat) : R i ≤ grade V P s.length := grade_mono _ _ (level_le _ _)
  by_cases bad : ∃ i, i ≤ s.length ∧ Q i
  · obtain ⟨i,hi,hq⟩ := bad
    obtain ⟨j,hj,fail,before⟩ := least_index Q i hq
    left
    refine ⟨level s j,Nat.lt_succ_of_le (level_le s j),j,Y,by omega,rfl,hy,?_,fail,?_⟩
    · intro k hk
      have ok : Div (2*(D (R k) : Int)) (Y k) := Classical.byContradiction (before k hk)
      exact shallow_increases g (grade_mono _ _ (level_mono s (by omega : k≤j))) (hu j) ok
    · intro k hk he
      have hh := hn k (by omega)
      rwa [he] at hh
  · right
    let p := Y s.length
    let S := fun k => Div (2*(D (V+k) : Int)) p
    have bound : S (rise P (level s s.length)) :=
      Classical.byContradiction (fun hb => bad ⟨s.length,Nat.le_refl _,hb⟩)
    obtain ⟨r,hr,yes,before⟩ := least_index S _ bound
    have hh := hn s.length (Nat.le_refl _)
    cases r with
    | zero =>
      exfalso
      apply far
      rw [← hw, List.drop_length, hw] at hh
      exact ⟨p,yes,hh⟩
    | succ r =>
      have hs := level_le s s.length
      have he : V+r < R s.length := by unfold R grade; omega
      have hh' := hu s.length
      have hl : V+r ≤ grade V P s.length := by omega
      have hd := g.halve (V+r) (by omega)
      have hdiv : Div (D (V+r)) p := by rw [hd]; exact yes
      have hno : ¬S r := before r (by omega)
      refine ⟨r,by unfold rise at hr; omega,Y,?_,hdiv,hno,near_lower g (by omega : V+r ≤ R s.length) hh' hh⟩
      rwa [g.den _ hl]

theorem crossing_total {s : Word} {X : Obs} {V P : Nat}
    (g : Grid N D (grade V P s.length)) (pos : ∀ k, 0 < (D k : Int))
    (hc : UniformCopy s N X) :
    2^(V+1) * count s.length (fun w => runaway s N D V P X w ∨ terminal s D V X w)
    ≤ (P+34)*2^s.length := by
  have hr := plateau_sum s.length (V+1) P (2^s.length) (s.length+1)
    (atLevel s N D V P X) (level_estimate g hc)
  rw [show P+34=P+32+2 by omega, Nat.add_mul (P+32)]
  exact union_cover (fun _ _ he => he) hr (terminal_bound s D V X pos)

end TMTerminal
