import TMLowBase

/-!
# Integrality and uniqueness for rational low-side quadratics

Representatives are arbitrary integers, so uniqueness is stated modulo
the corresponding precision. Choose u at which gcd(D,b^u) is maximal.
At precision n+u, multiplication by a nonzero D can then lose at most
u digits. Existence requires just one divisibility test at precision u.
-/

namespace TMLowIntegral
open TMLowBase TMLowForm TMLowRead

variable {b : ℕ} {ε : ℕ → Bool} {A B C D : ℤ} {z w : ℕ → ℤ}

theorem integer_image (b : ℕ) (ε : ℕ → Bool) (A B C : ℤ) :
    Image b ε A B C 1 (fun n => A*raw b ε n^2 + B*raw b ε n + C) :=
  ⟨fun _ _ h => polynomial_coherent b ε A B C h, by simp⟩

theorem stabilize (b : ℕ) (D : ℤ) (hD : D ≠ 0) :
    ∃ u : ℕ, ∀ n : ℕ, Int.gcd D ((b:ℤ)^(u+n)) = Int.gcd D ((b:ℤ)^u) := by
  classical
  let P := fun d : ℕ => ∃ k : ℕ, Int.gcd D ((b:ℤ)^k) = d
  have hpos : 0 < D.natAbs := by omega
  have bound (n : ℕ) : Int.gcd D ((b:ℤ)^n) ≤ D.natAbs :=
    Nat.le_of_dvd hpos (Int.natCast_dvd.mp (Int.gcd_dvd_left _ _))
  obtain ⟨u,hu⟩ := Nat.findGreatest_spec (P:=P) (bound 0) ⟨0,rfl⟩
  refine ⟨u,fun n => ?_⟩
  apply Nat.le_antisymm
  · rw [hu]
    exact Nat.le_findGreatest (bound _) ⟨u+n,rfl⟩
  · exact Nat.le_of_dvd (Int.gcd_pos_of_ne_zero_left _ hD)
      (Int.dvd_gcd (Int.gcd_dvd_left _ _) ((Int.gcd_dvd_right D _).trans
        (pow_dvd_pow _ (Nat.le_add_right _ _))))

theorem cancel (hb : 2 ≤ b) {u : ℕ}
    (hu : ∀ n : ℕ, Int.gcd D ((b:ℤ)^(u+n)) = Int.gcd D ((b:ℤ)^u))
    (n : ℕ) {x : ℤ} (h : (b:ℤ)^(u+n) ∣ D*x) : (b:ℤ)^n ∣ x := by
  let m := (b:ℤ)^(u+n)
  have hg : m ∣ (Int.gcd D m:ℤ)*x := by
    rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm D]
    exact dvd_add (dvd_mul_of_dvd_left h _)
      (dvd_mul_of_dvd_left (dvd_mul_right m _) _)
  have hd : (Int.gcd D m:ℤ) ∣ (b:ℤ)^u := by
    unfold m
    rw [hu]
    exact Int.gcd_dvd_right _ _
  have hp : (0:ℤ) < b := by omega
  apply (Int.mul_dvd_mul_iff_left (a := (b:ℤ)^u) (by positivity)).mp
  rw [← pow_add]
  exact hg.trans (mul_dvd_mul_right hd x)

theorem unique (hb : 2 ≤ b) (hD : D ≠ 0)
    (hz : Image b ε A B C D z) (hw : Image b ε A B C D w) (n : ℕ) :
    (b:ℤ)^n ∣ z n - w n := by
  obtain ⟨u,hu⟩ := stabilize b D hD
  have high : (b:ℤ)^n ∣ z (u+n) - w (u+n) := by
    apply cancel hb hu n
    rw [mul_sub]
    simpa using dvd_sub (hz.2 (u+n)) (hw.2 (u+n))
  have h := Nat.le_add_left n u
  exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr (hw.1 n _ h)).trans
    ((Int.modEq_iff_dvd.mpr high).trans (Int.modEq_iff_dvd.mpr (hz.1 n _ h)).symm))

theorem necessary (hz : Image b ε A B C D z) (n : ℕ) :
    (Int.gcd D ((b:ℤ)^n):ℤ) ∣ A*raw b ε n^2+B*raw b ε n+C := by
  have h := (Int.gcd_dvd_right D _).trans (hz.2 n)
  simpa using dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left D ((b:ℤ)^n)) (z n)) h

private theorem solve (D m y : ℤ) (h : (Int.gcd D m:ℤ) ∣ y) : ∃ x : ℤ, m ∣ D*x-y := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨Int.gcdA D m*q,-Int.gcdB D m*q,?_⟩
  rw [Int.gcd_eq_gcd_ab]
  ring

theorem sufficient (hb : 2 ≤ b) {u : ℕ}
    (hu : ∀ n : ℕ, Int.gcd D ((b:ℤ)^(u+n)) = Int.gcd D ((b:ℤ)^u))
    (h : (Int.gcd D ((b:ℤ)^u):ℤ) ∣ A*raw b ε u^2+B*raw b ε u+C) :
    ∃ z, Image b ε A B C D z := by
  let y := fun n => A*raw b ε n^2+B*raw b ε n+C
  have hy : Coherent b y := (integer_image b ε A B C).1
  have hs (n : ℕ) : ∃ x : ℤ, (b:ℤ)^(u+n) ∣ D*x-y (u+n) := by
    apply solve
    rw [hu]
    have hh := (Int.gcd_dvd_right D _).trans (hy u (u+n) (Nat.le_add_right _ _))
    simpa using dvd_add hh (show (Int.gcd D ((b:ℤ)^u):ℤ) ∣ y u from h)
  choose z hz using hs
  refine ⟨z,?_,?_⟩
  · intro n m hnm
    apply cancel hb hu n
    rw [mul_sub]
    have he := Nat.add_le_add_left hnm u
    have hx := (pow_dvd_pow (b:ℤ) he).trans (hz m)
    exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr (hz n)).symm.trans
      ((Int.modEq_iff_dvd.mpr (hy _ _ he)).trans (Int.modEq_iff_dvd.mpr hx)))
  · intro n
    have he := Nat.le_add_left n u
    exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr (hy _ _ he)).trans
      (Int.modEq_iff_dvd.mpr ((pow_dvd_pow (b:ℤ) he).trans (hz n))))

theorem criterion (hb : 2 ≤ b) (ε : ℕ → Bool) (A B C D : ℤ) (hD : D ≠ 0) :
    (∃ z, Image b ε A B C D z) ↔
    ∀ n : ℕ, (Int.gcd D ((b:ℤ)^n):ℤ) ∣ A*raw b ε n^2+B*raw b ε n+C := by
  constructor
  · rintro ⟨z,hz⟩
    exact necessary hz
  · intro h
    obtain ⟨u,hu⟩ := stabilize b D hD
    exact sufficient hb hu (h u)

end TMLowIntegral
