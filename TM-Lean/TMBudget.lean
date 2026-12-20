import TMSelector
/-! Dyadic union bounds over negative-sign counts. No cost depending on the
length of a stretch of copies. Only finite binary sums are used. -/
namespace TMBudget
open TMSelector
abbrev Ev := Word → Prop

theorem union_count (n : Nat) (E F : Ev) :
    count n (fun w => E w ∨ F w) ≤ count n E + count n F := by
  induction n generalizing E F with
  | zero =>
    by_cases e : E [] <;> by_cases f : F [] <;> simp [count,total,indicator,e,f]
  | succ n ih =>
    have h (b : Bool) := ih (fun w => E (w ++ [b])) (fun w => F (w ++ [b]))
    unfold count at *
    rw [total, total, total]
    have h0 := h false
    have h1 := h true
    exact Nat.le_trans (Nat.add_le_add h0 h1) (Nat.le_of_eq (Nat.add_add_add_comm _ _ _ _))

theorem union_cover {n D C K : Nat} {E F G : Ev}
    (cover : ∀ w : Word, w.length = n → E w → F w ∨ G w)
    (hf : D * count n F ≤ C) (hg : D * count n G ≤ K) :
    D * count n E ≤ C + K := by
  have hu := Nat.le_trans (count_mono n cover) (union_count n F G)
  exact Nat.le_trans (Nat.mul_le_mul_left D hu) (by rw [Nat.mul_add]; exact Nat.add_le_add hf hg)

theorem finite_sum (n D A m : Nat) (E : Nat → Ev)
    (h : ∀ i, i < m → D * count n (E i) ≤ A) :
    D * count n (fun w => ∃ i, i < m ∧ E i w) ≤ m*A := by
  induction m with
  | zero =>
    have hz : 1 * count n (fun w => ∃ i, i < 0 ∧ E i w) ≤ 0 * 2^n := by
      apply total_budget
      intros
      simp [indicator]
    simp only [Nat.one_mul,Nat.zero_mul,Nat.le_zero] at hz
    simp only [hz,Nat.mul_zero,Nat.zero_mul,Nat.le_refl]
  | succ m ih =>
    rw [Nat.succ_mul]
    apply union_cover _ (ih (fun i hi => h i (by omega))) (h m (by omega))
    rintro w _ ⟨i,hi,he⟩
    by_cases hl : i < m
    · exact .inl ⟨i,hl,he⟩
    · have : i=m := by omega
      subst i
      exact .inr he

theorem dyadic_sum (n v A m : Nat) (E : Nat → Ev)
    (h : ∀ i, i < m → 2^(v+i) * count n (E i) ≤ A) :
    2^v * count n (fun w => ∃ i, i < m ∧ E i w) ≤ 2*A := by
  induction m generalizing v E with
  | zero => exact Nat.le_trans (finite_sum n (2^v) A 0 E (by simp)) (by simp)
  | succ m ih =>
    have h' := ih (v+1) (fun i => E (i+1)) (fun i hi => by
      rw [show v+1+i=v+(i+1) by omega]
      exact h _ (by omega))
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at h'
    have ht := Nat.le_of_mul_le_mul_left h' (by decide)
    rw [Nat.two_mul]
    apply union_cover _ (h 0 (by omega)) ht
    rintro w _ ⟨i,hi,he⟩
    cases i with
    | zero => exact .inl he
    | succ i => exact .inr ⟨i,by omega,he⟩

def rise (P t : Nat) := (t-P)/16

theorem plateau_sum (n V P A m : Nat) (E : Nat → Ev)
    (h : ∀ t, t < m → 2^(V + rise P t) * count n (E t) ≤ A) :
    2^V * count n (fun w => ∃ t, t < m ∧ E t w) ≤ (P+32)*A := by
  let F (t : Nat) : Ev := fun w => t<m ∧ E t w
  have bound (t : Nat) : 2^(V + rise P t) * count n (F t) ≤ A := by
    by_cases ht : t<m
    · simpa [F,ht] using h t ht
    · have hz : 1 * count n (F t) ≤ 0 * 2^n := by
        apply total_budget
        intros
        simp [indicator,F,ht]
      simp only [Nat.one_mul,Nat.zero_mul,Nat.le_zero] at hz
      rw [hz, Nat.mul_zero]
      exact Nat.zero_le _
  have low := finite_sum n (2^V) A P F (fun i hi => by
    simpa [rise, Nat.sub_eq_zero_of_le (Nat.le_of_lt hi)] using bound i)
  let G (i : Nat) : Ev := fun w => ∃ j, j < 16 ∧ F (P + 16*i + j) w
  have high := dyadic_sum n V (16*A) m G (fun i _ =>
    finite_sum n _ A 16 (fun j => F (P + 16*i + j)) (fun j hj => by
      have eq : rise P (P+16*i+j) = i := by unfold rise; omega
      simpa [eq] using bound (P+16*i+j)))
  rw [Nat.add_mul, show 32*A=2*(16*A) by omega]
  apply union_cover _ low high
  rintro w _ ⟨t,ht,he⟩
  by_cases hlt : t<P
  · exact .inl ⟨t,hlt,ht,he⟩
  · right
    refine ⟨(t-P)/16,by omega,(t-P)%16,by omega,?_⟩
    rw [show P+16*((t-P)/16)+(t-P)%16=t by omega]
    exact ⟨ht,he⟩

end TMBudget
