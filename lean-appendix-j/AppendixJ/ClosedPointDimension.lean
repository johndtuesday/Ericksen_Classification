import AppendixJ.NormalGoingDown
import AppendixJ.CoordinateFlag
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace Ericksen.AppendixJ
open Algebra MvPolynomial
attribute [local instance] RingHom.ker_isPrime

/-- The closed point gives a particular endpoint for the lifted coordinate
flag in a finite Noether normalization, even when the point is singular. -/
theorem normalization_rank_le_local_dimension {k A : Type} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k A] {s : ℕ}
    (g : MvPolynomial (Fin s) k →ₐ[k] A) (inj : Function.Injective g)
    (finite : g.Finite) (x : A →ₐ[k] k) :
    (s : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime (RingHom.ker x)) := by
  let R := MvPolynomial (Fin s) k
  letI : Algebra R A := g.toRingHom.toAlgebra
  letI : Module.Finite R A := finite
  letI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr inj
  letI : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed (A := MvPolynomial (Fin s) k)
  letI : Algebra.HasGoingDown R A := normal_finite_going_down R A
  let Q := RingHom.ker x
  let a (i : Fin s) := x (g (X i))
  have atBase : (x.comp g).toRingHom = eval a := by
    apply ringHom_ext
    · intro z; simp
    · intro i; simp [a]
  have over : Q.under R = RingHom.ker (fixCoordinates a s).toRingHom := by
    rw [coordinate_kernel_last, ← atBase]
    rfl
  have flag := lifted_coordinate_flag a s le_rfl Q over
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),Ideal.height_eq_primeHeight]
  exact_mod_cast flag

/-- In a finite-type affine domain over a characteristic-zero field, a
bound at one rational closed point controls the transcendence degree of
the entire component. No smoothness or reducedness of a slice is needed. -/
theorem affine_trdeg_of_closed_point {k A : Type} [Field k] [CharZero k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (x : A →ₐ[k] k) (n : ℕ)
    (small : ringKrullDim (Localization.AtPrime (RingHom.ker x)) ≤ (n : WithBot ℕ∞)) :
    Algebra.trdeg k A ≤ n := by
  obtain ⟨s,g,inj,finite⟩ := exists_finite_inj_algHom_of_fg k A
  have low := (normalization_rank_le_local_dimension g inj finite x).trans small
  have sn : s ≤ n := by exact_mod_cast low
  let R := MvPolynomial (Fin s) k
  letI : Algebra R A := g.toRingHom.toAlgebra
  letI : Module.Finite R A := finite
  letI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun z => (g.commutes z).symm
  letI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr inj
  have tower := trdeg_add_eq (A := A) k R
  rw [trdeg_eq_zero (R := R) (A := A),add_zero] at tower
  rw [← tower,MvPolynomial.trdeg_of_isDomain]
  simpa using (show (s : Cardinal.{0}) ≤ n by exact_mod_cast sn)

end Ericksen.AppendixJ
