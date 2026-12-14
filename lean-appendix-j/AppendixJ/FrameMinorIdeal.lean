import AppendixJ.DeterminantalIdeal
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Ericksen.AppendixJ
open MvPolynomial Matrix
variable {K ι a : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype a]
variable {Q : Type*} [CommRing Q] [Algebra K Q]
variable (π : MvPolynomial ι K →ₐ[K] Q)

/-- A derivation on the affine quotient satisfies the polynomial chain rule
in the residue classes of the original coordinate functions. -/
theorem quotient_polynomial_chain (D : Derivation K Q Q) (p : MvPolynomial ι K) :
    D (π p) = ∑ k, π (pderiv k p) *
      D (π (X k)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show π (C c) = algebraMap K Q c from π.commutes c]
    simp
  | add p q hp hq => simp [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul,D.leibniz,hp]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib,
      pderiv_X,Pi.single_apply,apply_ite (π),map_one,map_zero]
    simp [mul_assoc,Finset.mul_sum]

/-- Columns are the values of the specified fields on the affine coordinates. -/
noncomputable def fieldMatrix (F : a → Derivation K Q Q) : Matrix ι a Q :=
  fun i j => F j (π (X i))

/-- Lie closure transports every determinantal ideal in the coordinate
ring. The ambient Jacobian gives row operations and the commutator
coefficients give column operations. -/
theorem field_minor_stable (onto : Function.Surjective π) (F : a → Derivation K Q Q) (H : Derivation K Q Q)
    (B : Matrix a a Q) (bracket : ∀ j x, ⁅H,F j⁆ x = ∑ v, F v x * B v j)
    (k : ℕ) {p : Q} (hp : p ∈ minorIdeal (fieldMatrix π F) k) :
    H p ∈ minorIdeal (fieldMatrix π F) k := by
  classical
  choose lift eq using fun i : ι => onto (H (π (X i)))
  let L : Matrix ι ι Q := fun i v => π (pderiv v (lift i))
  apply minor_ideal_stable H (fieldMatrix π F) L B _ k hp
  intro i j
  have comm := bracket j (π (X i))
  rw [Derivation.commutator_apply,← eq i,quotient_polynomial_chain π (F j) (lift i)] at comm
  exact (sub_eq_iff_eq_add.mp comm).trans (add_comm _ _)

end Ericksen.AppendixJ
