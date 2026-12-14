import AppendixJ.RationalDerivative
import AppendixJ.JacobianDimension

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open MvPolynomial Algebra
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {φ : P →ₐ[ℂ] K}

/-- The intermediate field in the projective construction is generated
by the normalized readings. They give fraction presentations inside it. -/
theorem fractions_of_generated (E : IntermediateField ℂ K) (ψ : P →ₐ[ℂ] E)
    (gen : E = IntermediateField.adjoin ℂ (Set.range fun i => E.val (ψ (X i)))) :
    PolynomialFractions ψ := by
  let f := E.val.comp ψ
  have frac (x : K) (h : x ∈ IntermediateField.adjoin ℂ (Set.range fun i => f (X i))) :
      ∃ n d : P, f d ≠ 0 ∧ x * f d = f n := by
    induction h using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨X i,1,by simp,by simp⟩
    | algebraMap c =>
      exact ⟨C c,1,by simp,by rw [map_one,mul_one]; exact (f.commutes c).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨m,s,ms,em⟩ := ha
      obtain ⟨n,t,nt,en⟩ := hb
      refine ⟨m*t+n*s,s*t,by rw [map_mul]; exact mul_ne_zero ms nt,?_⟩
      rw [map_add,map_mul,map_mul,map_mul,← em,← en]
      ring
    | mul a b _ _ ha hb =>
      obtain ⟨m,s,ms,em⟩ := ha
      obtain ⟨n,t,nt,en⟩ := hb
      refine ⟨m*n,s*t,by rw [map_mul]; exact mul_ne_zero ms nt,?_⟩
      rw [map_mul,map_mul,← em,← en]
      ring
    | inv a _ ha =>
      obtain ⟨m,s,ms,em⟩ := ha
      by_cases h : a = 0
      · exact ⟨0,1,by simp,by simp [h]⟩
      exact ⟨s,m,em ▸ mul_ne_zero h ms,by rw [← em,inv_mul_cancel_left₀ h]⟩
  intro x
  have hx : (x : K) ∈ IntermediateField.adjoin ℂ (Set.range fun i => f (X i)) := by
    exact SetLike.ext_iff.mp gen _ |>.mp x.property
  obtain ⟨n,d,nd,e⟩ := frac x hx
  refine ⟨n,d,fun a => nd ?_,Subtype.ext ?_⟩
  · change E.val (ψ d) = 0
    rw [a,map_zero]
  · exact e

/-- Localizing a finitely generated algebra at its nonzero elements
supplies the finite type condition for the separability argument. -/
theorem PolynomialFractions.essential (gen : PolynomialFractions φ) : EssFiniteType ℂ K := by
  classical
  let v := fun i : Fin 17 => φ (X i)
  let s := Finset.univ.image v
  have mem (p : P) : φ p ∈ Algebra.adjoin ℂ (s : Set K) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show φ (C c) = _ from φ.commutes c]
      exact (Algebra.adjoin ℂ (s : Set K)).algebraMap_mem c
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin
        (show v i ∈ s from Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  rw [essFiniteType_iff]
  refine ⟨s,fun a => ?_⟩
  obtain ⟨n,d,nd,e⟩ := gen a
  exact ⟨φ d,mem _,isUnit_iff_ne_zero.mpr nd,e.symm ▸ mem n⟩

/-- A derivation killing the readings is zero on every fraction. -/
theorem PolynomialFractions.derivation_zero (gen : PolynomialFractions φ)
    {k : Type*} [Field k] [Algebra ℂ k] [Algebra k K] [IsScalarTower ℂ k K]
    (D : Derivation k K K) (zero : ∀ i, D (φ (X i)) = 0) : D = 0 := by
  have poly (p : P) : D (φ p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show φ (C c) = _ from φ.commutes c,IsScalarTower.algebraMap_apply ℂ k K,D.map_algebraMap]
    | add p q hp hq => rw [map_add,map_add,hp,hq,zero_add]
    | mul_X p i hp => rw [map_mul,D.leibniz,zero,hp,smul_zero,smul_zero,zero_add]
  ext a
  obtain ⟨n,d,nz,h⟩ := gen a
  have e := congrArg D h
  rw [D.leibniz,poly,poly,smul_zero,zero_add,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left nz

end Ericksen.AppendixJ
