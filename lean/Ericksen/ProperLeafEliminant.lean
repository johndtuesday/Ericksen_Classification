import Ericksen.Cartesian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

namespace Ericksen.OneTwist
open Polynomial Set
noncomputable section

/-- Squared discriminant after multiplication by the square of h = s − v²,
where s is the sign of the radicand and v is the signed slope parameter. -/
def properGapNumerator {R : Type*} [CommRing R] (α d s h f : R) : R :=
  (α*h+s*d*f)^2-4*d*α*f*h^2

/-- Cleared numerator of the contraction in (N9). -/
def properWorkNumerator {R : Type*} [CommRing R] (α d s B h f v : R) : R :=
  s*d*f^2-α*f*h-α*B*s*v*h^2

/-- Polynomial residual after removing both square roots from the integrated
(N8) and the contraction (N9). It is defined over any commutative ring. -/
def properLeafResidual {R : Type*} [CommRing R] (α d s A B m c v : R) : R :=
  let h:=s-v^2
  let f:=A+B*v
  let e:=A*v+s*B
  let P:=properGapNumerator α d s h f
  let N:=properWorkNumerator α d s B h f v
  ((c^2*h+4*α^2*d*e^2)*P^3-4*m^2*α^2*v^2*d*N^2*h^4)^2-
    16*c^2*α^2*d*h*e^2*P^6

/-- The residual commutes with coefficient maps, including polynomial
evaluation and the embedding of the measured real coefficients in ℂ. -/
theorem proper_leaf_residual_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (α d s A B m c v : R) :
    g (properLeafResidual α d s A B m c v) =
      properLeafResidual (g α) (g d) (g s) (g A) (g B) (g m) (g c) (g v) := by
  simp [properLeafResidual,properGapNumerator,properWorkNumerator,map_ofNat]

/-- At either root of v² = s the eliminated identity forces A + Bv = 0. -/
theorem proper_leaf_infinity_value {α d s A B m c v : ℂ}
    (ha : α≠0) (hd : d≠0) (hs : s≠0) (root : v^2=s)
    (zero : properLeafResidual α d s A B m c v=0) : A+B*v=0 := by
  have h : s-v^2=0 := by rw [root,sub_self]
  have e : A*v+s*B=v*(A+B*v) := by rw [←root];ring
  have nz : v≠0 := by intro z;apply hs;rw [←root,z];norm_num
  by_contra live
  simp only [properLeafResidual,properGapNumerator,h,e,mul_zero,zero_mul,zero_add,add_zero,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),sub_zero] at zero
  simp only [pow_eq_zero_iff (by decide : 2≠0),pow_eq_zero_iff (by decide : 3≠0),mul_eq_zero,
    ha, hd, hs, nz, live, or_false, false_or, OfNat.ofNat_ne_zero] at zero

/-- If the cleared residual vanishes for infinitely many measured real
parameters, then both coefficients of the real profile vanish. -/
theorem proper_leaf_polynomial_obstruction {α d s A B m c : ℝ} (ha : α≠0) (hd : d≠0)
    (sign : s=1 ∨ s= -1) (inf : Set.Infinite {t : ℝ | properLeafResidual α d s A B m c t=0}) :
    A=0 ∧ B=0 := by
  let P : ℂ[X] := properLeafResidual (C (α:ℂ)) (C (d:ℂ)) (C (s:ℂ)) (C (A:ℂ))
    (C (B:ℂ)) (C (m:ℂ)) (C (c:ℂ)) X
  have ev (z : ℂ) : P.eval z=properLeafResidual (α:ℂ) d s A B m c z := by
    change Polynomial.evalRingHom z _=_
    rw [proper_leaf_residual_map]
    simp
  have vanish : P=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (inf.image Complex.ofReal_injective.injOn).mono
    rintro z ⟨t,ht,rfl⟩
    change P.eval (t:ℂ)=0
    rw [ev]
    have lifted:=proper_leaf_residual_map Complex.ofRealHom α d s A B m c t
    rw [show properLeafResidual α d s A B m c t=0 from ht,map_zero] at lifted
    exact lifted.symm
  obtain ⟨z,root⟩ : ∃ z : ℂ,z^2=(s:ℂ) := by
    rcases sign with h|h
    · exact ⟨1,by simp [h]⟩
    · exact ⟨Complex.I,by simp [h,Complex.I_sq]⟩
  have hs : (s:ℂ)≠0 := by rcases sign with h|h <;> simp [h]
  have value (v : ℂ) (h : v^2=(s:ℂ)) : (A:ℂ)+(B:ℂ)*v=0 :=
    proper_leaf_infinity_value (α:=(α:ℂ)) (d:=(d:ℂ)) (m:=(m:ℂ)) (c:=(c:ℂ)) (by exact_mod_cast ha) (by exact_mod_cast hd) hs h
      (by rw [←ev,vanish];simp)
  have plus:=value z root
  have minus:=value (-z) (by simpa using root)
  have nz : z≠0 := by intro h;apply hs;rw [←root,h];norm_num
  have bz : (B:ℂ)*z=0 := by linear_combination (plus-minus)/2
  have b : (B:ℂ)=0 := (mul_eq_zero.mp bz).resolve_right nz
  rw [b,zero_mul,add_zero] at plus
  exact ⟨by exact_mod_cast plus,by exact_mod_cast b⟩
end
end Ericksen.OneTwist
