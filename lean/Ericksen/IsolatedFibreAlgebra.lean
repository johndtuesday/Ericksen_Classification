import Ericksen.BracketFibreAlgebra
import Mathlib.RingTheory.Jacobson.Ring

namespace Ericksen.Plane
noncomputable section
open Ideal

variable {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]

/-- Every closed point of an affine algebra over an algebraically closed field
has residue field equal to the base field. The resulting character has precisely
the specified maximal ideal as its kernel. -/
theorem affine_residue_character (P : Ideal R) [P.IsMaximal] :
    ∃ φ : R →ₐ[K] K,RingHom.ker φ.toRingHom=P := by
  letI := Ideal.Quotient.field P
  letI : Module.Finite K (R ⧸ P):=finite_of_finite_type_of_isJacobsonRing K (R ⧸ P)
  let f:=Algebra.ofId K (R ⧸ P)
  have bij : Function.Bijective f:=IsAlgClosed.ringHom_bijective_of_isIntegral (algebraMap K (R ⧸ P))
    (fun x=>Algebra.IsIntegral.isIntegral x)
  let e:=AlgEquiv.ofBijective f bij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K P),?_⟩
  ext x
  change e.symm (Ideal.Quotient.mk P x)=0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

/-- If every closed point of a cut agrees with the specified vertex character,
then every element with zero vertex value has a power in the cut ideal. -/
theorem isolated_fibre_power (J : Ideal R) (ε : R →ₐ[K] K)
    (vertex : ∀ φ : R →ₐ[K] K,J≤RingHom.ker φ.toRingHom → φ=ε) {a : R} (ha : ε a=0) :
    ∃ n : ℕ,a^n∈J := by
  letI : IsJacobsonRing R:=isJacobsonRing_of_finiteType (A:=K) (B:=R)
  change a∈J.radical
  rw [J.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  intro P hP
  letI := hP.2
  obtain ⟨φ,eq⟩:=affine_residue_character (K:=K) P
  have same:=vertex φ (eq.symm ▸ hP.1)
  rw [←eq,same]
  exact ha

/-- The scheme-theoretic central fibre is finite dimensional even if it has
nilpotent elements. An empty fibre is allowed by the pointwise hypothesis. -/
theorem isolated_fibre_finite (J : Ideal R) (ε : R →ₐ[K] K)
    (vertex : ∀ φ : R →ₐ[K] K,J≤RingHom.ker φ.toRingHom → φ=ε) : Module.Finite K (R ⧸ J) := by
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨⟨?_⟩,inferInstance⟩
  intro z
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
  let c:=ε a
  obtain ⟨n,hn⟩:=isolated_fibre_power J ε vertex (a:=a-algebraMap K R c) (by simp [c])
  refine ⟨(Polynomial.X-Polynomial.C c)^n,(Polynomial.monic_X_sub_C c).pow n,?_⟩
  have h : (Ideal.Quotient.mk J a-algebraMap K (R ⧸ J) c)^n=0:=by
    change (Ideal.Quotient.mk J a-Ideal.Quotient.mk J (algebraMap K R c))^n=0
    rw [←map_sub,←map_pow,Ideal.Quotient.eq_zero_iff_mem];exact hn
  simpa using h

end
end Ericksen.Plane
