import TMLiftStep

/-!
# Reading both halves of a square from the periodic lift

Set D = b^M, H = b^j, r = b^(M-j), Q = (D-1)^2 and ξ = L^2/Q.
The coordinates in TMLiftStep.z have denominator Q. We work entirely
with integer numerators, including the exact witnesses for every integral
translation. All bounds apply to signed L, and include Q = 1.
-/

namespace TMReadout
open TMLiftStep (z den)
open TMError (scale add sub norm)

def inverse (D r : Int) := r*(2-D)

/-- The modular inverse used in the second coordinate. -/
theorem inverse_identity {D H r : Int} (hr : H*r=D) :
    H * inverse D r = 1 - den D := by
  unfold inverse den
  rw [← Int.mul_assoc, hr]
  grind

theorem inverse_mod {D H r : Int} (hr : H*r=D) :
    den D ∣ H * inverse D r - 1 := by
  exact ⟨-1, by rw [inverse_identity hr]; omega⟩

theorem low_inverse (D L r : Int) : (z D L r).2 = -(inverse D r * L^2) := by
  simp only [z, inverse]
  grind

/-- V represents the residue of ξ modulo H, since Q = 1 modulo H. -/
theorem low_residue {D H r L U V : Int} (hr : H*r=D) (h : L^2=D*U+V) :
    H ∣ L^2 - den D * V := by
  exact ⟨r*(U-(D-2)*V), by rw [h]; unfold den; grind⟩

/-- The exact second coordinate, including its integer translation.
Dividing by H Q gives y = V/H - ξ/H + r U. -/
theorem low_exact {D H r L U V : Int} (hr : H*r=D) (h : L^2=D*U+V) :
    H*(z D L r).2 - den D*V = H*den D*(r*U) - L^2 := by
  simp only [z,den,h]
  grind

/-- The high coordinate has a positive correction coming from both
the change of denominator and the remainder V. -/
theorem high_exact {D H r L U V : Int} (hr : H*r=D) (h : L^2=D*U+V) :
    D*(H*(z D L r).1 - den D*U) = (2*D-1)*L^2 + V*den D := by
  simp only [z,den,h]
  grind

theorem den_pos {D : Int} (hD : 2 ≤ D) : 0 < den D :=
  Int.pow_pos (by omega : 0 < D-1)

/-- The Euclidean bounds on U and V imply |L| ≤ D-1. No separate
positivity assumption on the signed prefix is required. -/
theorem prefix_square_le {D L U V : Int} (hD : 2 ≤ D) (h : L^2=D*U+V)
    (hU : U < D) (hV : V < D) : L^2 ≤ den D := by
  have hs : L^2 < D*D := by
    have ht := Int.mul_le_mul_of_nonneg_left (by omega : U ≤ D-1) (by omega : 0 ≤ D)
    rw [Int.mul_sub,Int.mul_one] at ht
    omega
  have hab : (L.natAbs:Int)*(L.natAbs:Int) = L^2 := by
    rw [Int.natAbs_mul_self']; grind
  have ha : (L.natAbs:Int) ≤ D-1 := by
    apply Classical.byContradiction
    intro ht
    have hd : D ≤ (L.natAbs:Int) := by omega
    have hb := Int.mul_le_mul hd hd (by omega) (by omega)
    omega
  rw [← hab,den,show (D-1)^2=(D-1)*(D-1) by grind]
  exact Int.mul_le_mul ha ha (by omega) (by omega)

theorem high_bound {D H r L U V : Int} (hD : 2 ≤ D) (hr : H*r=D)
    (h : L^2=D*U+V) (hU : U < D) (hv : 0 ≤ V) (hV : V < D) :
    0 ≤ H*(z D L r).1 - den D*U ∧ H*(z D L r).1 - den D*U < 3*den D := by
  have hQ := den_pos hD
  have hL := prefix_square_le hD h hU hV
  have h1 := Int.mul_nonneg (by omega : 0 ≤ 2*D-1) (Int.sq_nonneg L)
  have h2 := Int.mul_nonneg hv (by omega : 0 ≤ den D)
  have h3 := Int.mul_le_mul_of_nonneg_left hL (by omega : 0 ≤ 2*D-1)
  have h4 := Int.mul_lt_mul_of_pos_right hV hQ
  have he := high_exact hr h
  constructor
  · apply Int.le_of_mul_le_mul_left (a := D) _ (by omega)
    rw [Int.mul_zero, he]
    omega
  · apply Int.lt_of_mul_lt_mul_left (a := D) _ (by omega)
    rw [he, show D*(3*den D)=(2*D-1)*den D+D*den D+den D by grind]
    omega

/-- Difference of representatives after removing the integer translation
(0,r U). Dividing this numerator by H Q gives the actual readout error. -/
def residual (D H r L U V : Int) :=
  sub (scale H (z D L r)) (add (scale (den D) (U,V)) (scale (H*den D) (0,r*U)))

theorem residual_exact {D H r L U V : Int} (hr : H*r=D) (h : L^2=D*U+V) :
    residual D H r L U V = (H*(z D L r).1 - den D*U, -(L^2)) := by
  have hy := low_exact hr h
  apply Prod.ext <;> simp [residual,sub,add,scale] <;> omega

/-- A single uniform bound for the two coordinates: distance < 3/H on
the torus under the stated positive-denominator convention. -/
theorem readout_bound {D H r L U V : Int} (hD : 2 ≤ D) (hr : H*r=D)
    (h : L^2=D*U+V) (hU : U < D) (hv : 0 ≤ V) (hV : V < D) :
    (norm (residual D H r L U V) : Int) < 3*den D := by
  have hp := den_pos hD
  have hn := Int.sq_nonneg L
  have hs := prefix_square_le hD h hU hV
  have hh := high_bound hD hr h hU hv hV
  rw [residual_exact hr h]
  simp only [norm]
  omega

/-- Explicit witnesses for every H = b^j dividing D = b^M, including j=M. -/
theorem radix_readout {b : Int} {M j : Nat} {L U V : Int} (hb : 2 ≤ b^M) (hj : j ≤ M)
    (h : L^2=b^M*U+V) (hU : U < b^M) (hv : 0 ≤ V) (hV : V < b^M) :
    let D := b^M
    let H := b^j
    let r := b^(M-j)
    den D ∣ H * inverse D r - 1 ∧
    H ∣ L^2 - den D * V ∧
    H*(z D L r).2 - den D*V = H*den D*(r*U) - L^2 ∧
    (norm (residual D H r L U V) : Int) < 3*den D := by
  have hr : b^j*b^(M-j)=b^M := by rw [← Int.pow_add, Nat.add_sub_of_le hj]
  exact ⟨inverse_mod hr, low_residue hr h, low_exact hr h,
    readout_bound hb hr h hU hv hV⟩

/-- At j=M the first coordinate differs from (L/D)^2 by less than 2/D
and the second coordinate is V/D - ξ/D modulo one. -/
theorem endpoint {D L U V : Int} (hD : 2 ≤ D) (h : L^2=D*U+V)
    (hU : U < D) (hV : V < D) :
    (0 ≤ D^2*(z D L 1).1 - L^2*den D ∧
     D^2*(z D L 1).1 - L^2*den D < 2*D*den D) ∧
    D*(z D L 1).2 - den D*V = D*den D*U - L^2 := by
  have hQ := den_pos hD
  have hs := prefix_square_le hD h hU hV
  have h1 := Int.mul_nonneg (by omega : 0 ≤ 2*D-1) (Int.sq_nonneg L)
  have h2 := Int.mul_le_mul_of_nonneg_left hs (by omega : 0 ≤ 2*D-1)
  rw [Int.sub_mul (2*D) 1 (den D), Int.one_mul] at h2
  rw [show D^2*(z D L 1).1 - L^2*den D = (2*D-1)*L^2 by simp [z,den]; grind]
  refine ⟨by omega, ?_⟩
  simpa only [Int.one_mul] using low_exact (Int.mul_one D) h

/-- Adjacent readouts agree after multiplying both coordinates by the radix. -/
theorem adjacent (D L b r : Int) : scale b (z D L r) = z D L (b*r) := by
  simp [scale,z]
  grind

/-- At the wrap from j=0 to j=M the sum of the two coordinates
changes by exactly the integer L^2 on dividing by the denominator. -/
theorem cyclic_sum (D L : Int) :
    (z D L D).1 + (z D L D).2 =
      (z D L 1).1 + (z D L 1).2 + den D * L^2 := by
  simp [z,den]
  grind

end TMReadout
