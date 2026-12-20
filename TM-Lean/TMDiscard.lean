import TMMarkov
/-! Discard a prefix only if its row is still not a positive multiple of
a mixed row. Failure forces a doubling in *each* preceding step. -/
namespace TMDiscard
open TMGeometry TMSelector TMMarkov
open TMContraction (norm)

def usable (p : Point) : Prop :=
  ∃ a : Nat, 0 < a ∧ ∃ u : Point, mixed u ∧ p = TMError.scale a u

def act (s w : List Bool) (p : Point) := rows (s.zip w).reverse p

theorem row_scale (s c : Bool) (a : Int) (p : Point) :
    rowStep s c (TMError.scale a p) = TMError.scale a (rowStep s c p) := by
  cases c <;> simp [rowStep,TMError.scale] <;> grind

theorem rows_scale (w : TMGeometry.Word) (a : Int) (p : Point) :
    rows w (TMError.scale a p) = TMError.scale a (rows w p) := by
  induction w with
  | nil => rfl
  | cons v w ih => obtain ⟨s,c⟩ := v; rw [rows,rows,ih,row_scale]

theorem usable_step {p : Point} (s c : Bool) (h : usable p) : usable (rowStep s c p) := by
  obtain ⟨a,ha,u,hu,rfl⟩ := h
  refine ⟨a,ha,_,?_,row_scale s c _ _⟩
  unfold mixed at *
  cases s <;> cases c <;> simp [rowStep,coeff] <;> omega

theorem norm_scale (p : Point) (a : Nat) :
    norm (TMError.scale a p) = a * norm p := by
  simp [norm,TMError.scale,Int.natAbs_mul,Nat.mul_add]

theorem row_nonzero (s c : Bool) {p : Point} (hp : p ≠ (0,0)) :
    rowStep s c p ≠ (0,0) := by
  cases s <;> cases c <;> simp [rowStep,coeff,Prod.ext_iff] at * <;> omega

theorem rows_nonzero (w : TMGeometry.Word) {p : Point} (hp : p ≠ (0,0)) :
    rows w p ≠ (0,0) := by
  induction w with
  | nil => exact hp
  | cons v w ih => obtain ⟨s,c⟩ := v; exact row_nonzero s c ih

theorem obstruction (w : TMGeometry.Word) {p : Point} (hp : p ≠ (0,0))
    (hu : ¬usable (rows w p)) : ∃ u, u ≠ (0,0) ∧ rows w p = TMError.scale ((2:Int)^w.length) u := by
  induction w with
  | nil => exact ⟨p,hp,by simp [rows,TMError.scale]⟩
  | cons v w ih =>
    obtain ⟨s,c⟩ := v
    rw [rows] at hu
    obtain ⟨u,un,h⟩ := ih (fun h => hu (usable_step s c h))
    have hnm : ¬mixed u := by
      intro hum
      apply hu
      apply usable_step
      exact ⟨2^w.length,Nat.pow_pos (by decide),u,hum,by simpa using h⟩
    have ev : ∃ y, rowStep s c u = TMError.scale 2 y := by
      refine ⟨((rowStep s c u).1/2,(rowStep s c u).2/2),?_⟩
      unfold mixed at hnm
      cases s <;> cases c <;> simp [rowStep,coeff,TMError.scale] <;> omega
    obtain ⟨y,hy⟩ := ev
    refine ⟨y,?_,?_⟩
    · intro he
      apply row_nonzero s c un
      simp [hy,he,TMError.scale]
    · rw [rows,h,row_scale,hy,List.length_cons,Int.pow_succ]
      simp [TMError.scale,Int.mul_assoc]

theorem norm_growth (w : TMGeometry.Word) (p : Point) :
    norm (rows w p) ≤ 3^w.length * norm p := by
  induction w with
  | nil => simp [rows]
  | cons v w ih =>
    obtain ⟨s,c⟩ := v
    have h (q : Point) : norm (rowStep s c q) ≤ 3 * norm q := by
      have hh := Int.natAbs_add_le q.1 q.2
      cases s <;> cases c <;> simp [rowStep,coeff,norm,Int.natAbs_mul] <;> omega
    rw [rows,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (h _) (Nat.mul_le_mul_left _ ih)

/-- The prefix exception mass times 4^t is at most 3^t times
the original norm, where t is half the number of negative signs. -/
theorem discard (s : List Bool) (p : Point) (hp : p ≠ (0,0)) :
    4^(s.count true/2) * count s.length (fun w => ¬ usable (act s w p)) ≤
      3^(s.count true/2)*norm p*2^s.length := by
  have le : 2^s.length * count s.length (fun w => ¬ usable (act s w p)) ≤
      TMContraction.rowTotal s p := by
    unfold TMContraction.rowTotal
    rw [count, ← total_scale, ← path_sum s (fun f => norm (f p))]
    apply total_mono
    intro w hw
    by_cases bad : ¬usable (act s w p)
    · rw [indicator_of_true bad,Nat.mul_one]
      obtain ⟨u,hn,hu⟩ := obstruction (s.zip w).reverse hp bad
      have hlen : (s.zip w).reverse.length=s.length := by simp [hw]
      rw [hu,hlen]
      have hn' : 0 < norm u := by simp [norm,Prod.ext_iff] at *; omega
      simpa using (show 2^s.length ≤ norm (TMError.scale ((2^s.length:Nat):Int) u) by
        rw [norm_scale]; exact Nat.le_mul_of_pos_right _ hn')
    · rw [indicator_of_false bad,Nat.mul_zero]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left (c := 2^s.length) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ le)
  apply Nat.le_trans (TMContraction.row_contraction s p)
  rw [show (4:Nat)^s.length=2^s.length*2^s.length by
    change (2*2:Nat)^_=_;rw [Nat.mul_pow]]
  exact Nat.le_of_eq (by ac_rfl)
end TMDiscard
