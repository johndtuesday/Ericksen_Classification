import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Unramified.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace Ericksen.AppendixJ
open MvPolynomial Algebra
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

/-- Differentiate a polynomial relation at a field-valued generic point.
The coefficients lie in a subfield on which the derivation vanishes. -/
theorem differentiate_readings {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {ι : Type} [Fintype ι] (D : Derivation K L L) (x : ι → L) (p : MvPolynomial ι k) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C,pderiv_C,map_zero,zero_mul,Finset.sum_const_zero]
    rw [IsScalarTower.algebraMap_apply k K L, D.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul,aeval_X,Derivation.leibniz,pderiv_mul,map_add,smul_eq_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hp, Finset.mul_sum]
    congr 1
    · simp [pderiv_X,Pi.single_apply, mul_ite, ite_mul]
    · apply Finset.sum_congr rfl
      intro i _
      ring

/-- Over a field the universal differentials vanish if scalar-valued
derivations vanish. Linear functionals separate all vectors, also in
infinite dimension. -/
theorem unramified_of_scalar_derivations (K L : Type) [Field K] [Field L] [Algebra K L]
    (zero : ∀ D : Derivation K L L, D = 0) : FormallyUnramified K L := by
  constructor
  constructor
  intro x y
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro f
  have h := zero (KaehlerDifferential.linearMapEquivDerivation K L f)
  have eq : f = 0 := (KaehlerDifferential.linearMapEquivDerivation K L).injective
    (h.trans (map_zero _).symm)
  simp [eq]

/-- An invertible square block of polynomial relations bounds the
transcendence degree of the entire function field by the complementary
coordinates. The relations may be redundant and the original point singular. -/
theorem trdeg_of_jacobian_block {k L : Type} [Field k] [Field L] [Algebra k L]
    [EssFiniteType k L] {ι : Type} [Fintype ι] {r n : ℕ}
    (order : Fin r ⊕ Fin n ≃ ι) (x : ι → L)
    (generate : IntermediateField.adjoin k (Set.range x) = ⊤)
    (p : Fin r → MvPolynomial ι k) (relations : ∀ i, aeval x (p i) = 0)
    (pivot : (Matrix.of (fun i j => aeval x (pderiv (order (.inl j)) (p i)))).det ≠ 0) :
    trdeg k L ≤ n := by
  classical
  let s := Set.range (fun j : Fin n => x (order (.inr j)))
  let K := IntermediateField.adjoin k s
  letI : EssFiniteType K L := EssFiniteType.of_comp k K L
  haveI : FormallyUnramified K L := by
    apply unramified_of_scalar_derivations
    intro D
    have free (i : Fin n) : D (x (order (.inr i))) = 0 :=
      D.map_algebraMap (⟨_, IntermediateField.subset_adjoin k s ⟨i,rfl⟩⟩ : K)
    let A := Matrix.of (fun i j => aeval x (pderiv (order (.inl j)) (p i)))
    have killed : A.mulVec (fun j => D (x (order (.inl j)))) = A.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      have h := differentiate_readings D x (p i)
      rw [relations i, map_zero] at h
      rw [← Equiv.sum_comp order, Fintype.sum_sum_type] at h
      simpa [Matrix.mulVec,dotProduct,A,free] using h.symm
    have solved := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr pivot)) killed
    have dx (i : ι) : D (x i) = 0 := by
      obtain ⟨j,rfl⟩ := order.surjective i
      cases j with
      | inl j => exact congrFun solved j
      | inr j => exact free j
    ext y
    have mem : y ∈ IntermediateField.adjoin k (Set.range x) := generate ▸ trivial
    change D y = 0
    induction mem using IntermediateField.adjoin_induction with
    | mem v hv => obtain ⟨i,rfl⟩ := hv; exact dx i
    | algebraMap c => rw [IsScalarTower.algebraMap_apply k K L, D.map_algebraMap]
    | add a b _ _ ha hb => simp [ha,hb]
    | mul a b _ _ ha hb => simp [D.leibniz,ha,hb]
    | inv a _ ha => simp [D.leibniz_inv,ha]
  haveI : Algebra.IsSeparable K L := FormallyUnramified.isSeparable K L
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k s) L := Algebra.IsAlgebraic.trans _ K _
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k s).trans
    (by simpa [s] using Cardinal.mk_range_le (f := fun j : Fin n => x (order (.inr j))))

end Ericksen.AppendixJ
