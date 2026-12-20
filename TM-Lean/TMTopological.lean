import TMNecessity
import TMVaryNormal
import TMChain

/-!
# Arbitrary families of masks

Only one possible counterexample at each sample length is needed. The
resulting countable family is amenable to the sequence form of uniformity.
Compactness converts infinitely many complements in every limiting mask
into the divergence of the minimum complement count.
-/

namespace TMTopological
open TMNormal TMWindows Filter Topology

variable {b : ℕ}

def Uniform (b : ℕ) (E : Set (ℕ → Bool)) (a d c : ℚ) : Prop :=
  ∀ l w : ℕ, w < b^l → ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop,
    ∀ ε ∈ E, |freq b (quad a d c (TMSeries.c b ε)) l w N - 1/(b:ℝ)^l| < δ

theorem uniform (E : Set (ℕ → Bool)) (a d c : ℚ)
    (h : ∀ e : ℕ → ℕ → Bool, (∀ i, e i ∈ closure E) →
      TMVaryNormal.Normal b (fun i => quad a d c (TMSeries.c b (e i)))) :
    Uniform b E a d c := by
  classical
  intro l w hw δ hδ
  rcases E.eq_empty_or_nonempty with he|⟨e₀,he₀⟩
  · simp [he]
  let good := fun N ε => |freq b (quad a d c (TMSeries.c b ε)) l w N - 1/(b:ℝ)^l| < δ
  have select (N : ℕ) : ∃ ε ∈ E, good N ε → ∀ η ∈ E, good N η := by
    by_cases hall : ∀ η ∈ E, good N η
    · exact ⟨e₀,he₀,fun _ => hall⟩
    push Not at hall
    obtain ⟨ε,hε,hbad⟩ := hall
    exact ⟨ε,hε,fun hok => (hbad hok).elim⟩
  choose e he hc using select
  filter_upwards [h e (fun i => subset_closure (he i)) l w hw δ hδ] with N hN
  exact hc N (hN N)

theorem necessary (hb : 2 ≤ b) (E : Set (ℕ → Bool)) (a d c : ℚ) :
    Uniform b E a d c → ∀ ε ∈ closure E, TMIrrational.Infinite ε :=
  TMNecessity.uniform_necessary hb E a d c

theorem continuous_count (n : ℕ) : Continuous (fun ε => negatives ε n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := (continuous_of_discreteTopology
      (f := fun e : Bool => if e then (1:ℕ) else 0)).comp
        (continuous_apply (A:=fun _ : ℕ => Bool) n)
    exact ih.add hc

theorem many (K : Set (ℕ → Bool)) (hc : IsCompact K)
    (hi : ∀ ε ∈ K, TMIrrational.Infinite ε) (M : ℕ) :
    ∀ᶠ n in atTop, ∀ ε ∈ K, M ≤ negatives ε n := by
  induction M with
  | zero => exact Eventually.of_forall (fun _ _ _ => Nat.zero_le _)
  | succ M ih =>
    obtain ⟨n₀,h₀⟩ := eventually_atTop.mp ih
    obtain ⟨J,hJ⟩ := TMIrrational.bounded_search K hc hi n₀
    filter_upwards [eventually_ge_atTop (J+2)] with n hn
    intro ε hε
    obtain ⟨i,hi₀,hiJ,hneg⟩ := hJ ε hε
    have h : M+1 ≤ negatives ε (i+2) := by
      rw [negatives,ite_eq_left hneg]
      exact Nat.succ_le_succ (h₀ _ (by omega) ε hε)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+2 ≤ n by omega)
    rw [TMChain.negatives_add]
    exact h.trans (Nat.le_add_right _ _)

theorem criterion (E : Set (ℕ → Bool)) :
    (∀ ε ∈ closure E, TMIrrational.Infinite ε) ↔
    ∀ M : ℕ, ∀ᶠ n in atTop, ∀ ε ∈ E, M ≤ negatives ε n := by
  constructor
  · intro h M
    filter_upwards [many (closure E) isClosed_closure.isCompact h M] with n hn
    exact fun ε hε => hn ε (subset_closure hε)
  intro h ε hε n
  by_contra hf
  push Not at hf
  have eq (k : ℕ) (hk : n ≤ k) : negatives ε k = negatives ε n := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [negatives,ite_eq_right (hf k hk),Nat.add_zero,ih]
  obtain ⟨k,hk,hle⟩ := ((h (negatives ε n + 1)).and (eventually_ge_atTop n)).exists
  have closed : IsClosed {η | negatives ε n + 1 ≤ negatives η k} :=
    isClosed_le continuous_const (continuous_count k)
  have hm : negatives ε n + 1 ≤ negatives ε k :=
    closure_minimal (fun η hη => hk η hη) closed hε
  rw [eq k hle] at hm
  omega

end TMTopological
