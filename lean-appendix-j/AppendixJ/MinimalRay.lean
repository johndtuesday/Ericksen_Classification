import AppendixJ.OrbitAction

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1500000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {I Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    (M : ComponentFields I B)

/-- Minimality on the puncture, expressed by reverse inclusion of
prime invariant ideals with a surviving bracket coordinate. -/
def ComponentFields.minimalOn (Z : Ideal P) : Prop :=
  ∀ J : Ideal (P ⧸ I), Z ≤ J.comap (Ideal.Quotient.mk I) → J.IsPrime →
    (∀ f ∈ J, M.E f ∈ J) → (∀ j f, f ∈ J → M.D j f ∈ J) →
    (∃ i : Fin 17, cylinderWeight i = 1 ∧ Ideal.Quotient.mk I (X i) ∉ J) →
    J.comap (Ideal.Quotient.mk I) ≤ Z

theorem ComponentFields.orbit_kernel {x : Fin 17 → ℂ} (sub : I ≤ Z)
    (hx : x ∈ zeroLocus Z) (nx : x ≠ 0) (L : PolynomialFamily Z B)
    (minimal : M.minimalOn Z)
    (rad : ∀ j, ∃ c : ℂ, (B.map (eval x)).col j = c • jetEuler x) :
    RingHom.ker (orbitPolynomial x).toRingHom = Z := by
  have hit := orbitPolynomial_hit x L.graded hx
  let χ := Ideal.Quotient.liftₐ I (orbitPolynomial x) (fun _ h => hit (sub h))
  have comp : ∀ f, χ (Ideal.Quotient.mkₐ ℂ I f) = orbitPolynomial x f := fun _ => rfl
  refine le_antisymm (minimal (RingHom.ker χ.toRingHom) hit (RingHom.ker_isPrime _) ?_ ?_ ?_) hit
  · intro f hf
    change χ f = 0 at hf
    change χ (M.E f) = 0
    rw [M.orbit_euler χ comp,hf,map_zero,mul_zero]
  · intro j f hf
    obtain ⟨c,hc⟩ := rad j
    change χ f = 0 at hf
    change χ (M.D j f) = 0
    rw [M.orbit_spatial χ comp L.weights j hc,hf,map_zero,mul_zero]
  · obtain ⟨i,wt,ne⟩ := L.brackets x hx nx
    refine ⟨i,wt,fun h => ne ?_⟩
    change orbitPolynomial x (X i) = 0 at h
    simpa [orbitPolynomial_X] using congrArg (Polynomial.eval 1) h

variable {s u : ℂ} (spec : SimpleRuler s 1 u) (sub : I ≤ Z)
  (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))
  [Z.IsPrime] (L : PolynomialFamily Z B)
include spec sub M co L

theorem PolynomialFamily.radial {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (j : Fin 3) : ∃ c : ℂ, (B.map (eval x)).col j = c • jetEuler x := by
  rcases L.alternatives spec sub M co with h|h
  · exact ⟨0,by rw [(h x hx nx).1,zero_smul]; rfl⟩
  · obtain ⟨m,a,b,_,_,rates⟩ := (h x hx nx).2
    exact ⟨_,rates j⟩

theorem PolynomialFamily.single_ray (minimal : M.minimalOn Z)
    (G : ProjectiveReading Z) {y : Fin 17 → ℂ} (hy : y ∈ zeroLocus Z) (ny : y ≠ 0) :
    ∃ k : ℂˣ, y = scale cylinderWeight k G.x := by
  have nx : G.x ≠ 0 := fun zero => one_ne_zero (G.normalized.symm.trans (congrFun zero G.q))
  have hx : G.x ∈ zeroLocus Z := fun _ h => G.slice.hit h
  have ker := M.orbit_kernel sub hx nx L minimal (L.radial M spec sub co hx nx)
  have coord (i : Fin 17) : y i = y G.q ^ cylinderWeight i * G.x i := by
    have h : X i - X G.q ^ cylinderWeight i * C (G.x i) ∈ Z := by
      apply ker.le
      change orbitPolynomial G.x _ = 0
      rw [map_sub,map_mul,map_pow,orbitPolynomial_X,orbitPolynomial_X,orbitPolynomial_C,
        G.slice.weight,G.normalized,map_one,mul_one,pow_one,sub_self]
    simpa [sub_eq_zero] using hy _ h
  have n : y G.q ≠ 0 := by
    intro zero
    apply ny
    funext i
    have pos : 0 < cylinderWeight i := by fin_cases i <;> decide
    rw [coord i,zero,zero_pow pos.ne',zero_mul]
    rfl
  exact ⟨Units.mk0 _ n,funext coord⟩

theorem PolynomialFamily.unique_projective (minimal : M.minimalOn Z) :
    Subsingleton (ProjectiveReading Z) := by
  refine ⟨fun y z => ?_⟩
  have nz : z.x ≠ 0 := fun zero => one_ne_zero (z.normalized.symm.trans (congrFun zero z.q))
  obtain ⟨k,e⟩ := L.single_ray M spec sub co minimal y (y := z.x) (fun _ h => z.slice.hit h) nz
  exact (y.unique_scale z k e).2

end Ericksen.AppendixJ
