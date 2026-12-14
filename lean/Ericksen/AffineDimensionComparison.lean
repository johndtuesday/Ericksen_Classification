import Ericksen.RealCoordinateNormalization
import Ericksen.ProjectionDimension

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Algebra

/-- A finite Krull-dimension upper bound for an affine complex domain also
bounds its transcendence degree. Noether normalization supplies the polynomial
subring and going up bounds its number of variables. -/
theorem affine_domain_trdeg_bound (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (n : ℕ) (dim : ringKrullDim A≤(n:WithBot ℕ∞)) :
    Algebra.trdeg ℂ A≤n := by
  obtain ⟨s,g,inj,int⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let B := MvPolynomial (Fin s) ℂ
  letI : Algebra B A := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ B A := IsScalarTower.of_algebraMap_eq fun z => (g.commutes z).symm
  letI : Algebra.IsIntegral B A := ⟨int⟩
  letI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr inj
  have tower := trdeg_add_eq (A:=A) ℂ B
  rw [trdeg_eq_zero (R:=B) (A:=A),add_zero] at tower
  have low := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R:=ℂ) (Fin s)
  have hs : (s:WithBot ℕ∞)≤n := by
    simpa [ringKrullDim_eq_zero_of_field] using low.trans ((integral_dimension_le g.toRingHom inj int).trans dim)
  have sn : s≤n := by exact_mod_cast hs
  rw [←tower,MvPolynomial.trdeg_of_isDomain]; simpa using (show (s:Cardinal.{0})≤n by exact_mod_cast sn)

/-- The same dimension comparison holds for a reducible or nonreduced affine
complex ring. Each algebraically independent family survives in a prime
quotient, by contraction from a polynomial ring with zero kernel. -/
theorem affine_ring_trdeg_bound (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (n : ℕ) (dim : ringKrullDim A≤(n:WithBot ℕ∞)) : Algebra.trdeg ℂ A≤n := by
  apply ciSup_le'
  rintro ⟨s,ind⟩
  let g := aeval (fun i : s => (i:A)) (R:=ℂ)
  have mono : Function.Injective g := algebraicIndependent_iff_injective_aeval.mp ind
  letI : (⊥ : Ideal (MvPolynomial s ℂ)).IsPrime := Ideal.bot_prime
  obtain ⟨Q,_,prime,contract⟩ := Ideal.exists_ideal_comap_le_prime (f:=g) (⊥ : Ideal (MvPolynomial s ℂ)) (⊥ : Ideal A)
    (Ideal.comap_bot_le_of_injective g mono)
  letI := prime
  let h := (Ideal.Quotient.mkₐ ℂ Q).comp g
  have hinj : Function.Injective h := by
    apply (injective_iff_map_eq_zero h).mpr
    intro p hp
    exact contract (show g p∈Q from Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have le := trdeg_le_of_injective h hinj
  rw [MvPolynomial.trdeg_of_isDomain] at le
  have bound := affine_domain_trdeg_bound (A ⧸ Q) n
    ((ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective).trans dim)
  simpa using le.trans bound

end
end Ericksen.Plane
