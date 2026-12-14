import AppendixJ.FamilyIncidence

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1450000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {I Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}

theorem ProjectiveReading.orbit_ring (G : ProjectiveReading Z)
    (ker : RingHom.ker (orbitPolynomial G.x).toRingHom = Z) :
    ∃ e : (P ⧸ Z) ≃ₐ[ℂ] Polynomial ℂ,
      ∀ f, e (Ideal.Quotient.mkₐ ℂ Z f) = orbitPolynomial G.x f := by
  let ψ := Ideal.Quotient.liftₐ Z (orbitPolynomial G.x) (fun _ h => ker.ge h)
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr (ker.le h)
  let z := Ideal.Quotient.mkₐ ℂ Z (X G.q)
  have sec : ψ.comp (Polynomial.aeval z) = AlgHom.id ℂ (Polynomial ℂ) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,Polynomial.aeval_X]
    change orbitPolynomial G.x (X G.q) = Polynomial.X
    rw [orbitPolynomial_X,G.slice.weight,G.normalized,pow_one,map_one,mul_one]
  have sur : Function.Surjective ψ :=
    fun p => ⟨Polynomial.aeval z p,DFunLike.congr_fun sec p⟩
  exact ⟨AlgEquiv.ofBijective ψ ⟨inj,sur⟩,fun _ => rfl⟩

variable (M : ComponentFields I B) {s u : ℂ} (spec : SimpleRuler s 1 u) (sub : I ≤ Z)
  (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))
  [Z.IsPrime] (L : PolynomialFamily Z B) (minimal : M.minimalOn Z)
  {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
include M spec sub co L minimal hx nx

/-- Including the vertex, the minimal family has the polynomial
ring in the scale as its coordinate ring. This holds on either branch. -/
theorem PolynomialFamily.minimal_ring :
    ∃ (y : ProjectiveReading Z) (e : (P ⧸ Z) ≃ₐ[ℂ] Polynomial ℂ),
      ∀ f, e (Ideal.Quotient.mkₐ ℂ Z f) = orbitPolynomial y.x f := by
  obtain ⟨_,G,_⟩ := L.graded.generated_slice hx nx L.brackets
  obtain ⟨y⟩ := G.reading_nonempty (G.puncture_of_brackets L.brackets)
  have ny : y.x ≠ 0 := fun zero => one_ne_zero (y.normalized.symm.trans (congrFun zero y.q))
  have hy : y.x ∈ zeroLocus Z := fun _ h => y.slice.hit h
  exact ⟨y,y.orbit_ring (M.orbit_kernel sub hy ny L minimal (L.radial M spec sub co hy ny))⟩

theorem PolynomialFamily.minimal_dimension : Algebra.trdeg ℂ (P ⧸ Z) = 1 := by
  obtain ⟨_,e,_⟩ := L.minimal_ring M spec sub co minimal hx nx
  rw [e.trdeg_eq,Polynomial.trdeg_of_isDomain]

end Ericksen.AppendixJ
