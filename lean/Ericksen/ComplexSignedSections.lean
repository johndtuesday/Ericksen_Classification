import Ericksen.ComponentOrbitGrading
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility

/-- Compose two weighted scales, over any commutative semiring. -/
theorem scale_state_mul {A : Type*} [CommSemiring A] (s t : A) (x : Fin 17 → A) :
    scaleState s (scaleState t x)=scaleState (s*t) x := by
  funext i; simp [scaleState,mul_pow,mul_assoc]

private theorem component_scale_eval {I : Ideal StateRing} {x : Fin 17 → ℂ} (hx : x∈zeroLocus I)
    (p : StateRing) (t : ℂ) :
    (universalStateOrbit I p).eval₂ (Ideal.Quotient.lift I (eval x) (fun _ h => hx _ h)) t=
    eval (scaleState t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [universalStateOrbit,aeval_C,Polynomial.algebraMap_apply,Polynomial.eval₂_C,eval_C]
    change Ideal.Quotient.lift I (eval x) _ (Ideal.Quotient.mk I (C a))=a
    simp
  | add p q h e => simp [h,e,Polynomial.eval₂_add]
  | mul_X p i h =>
    rw [map_mul,map_mul,Polynomial.eval₂_mul,h]
    congr 1; simp [universalStateOrbit,scaleState,Polynomial.eval₂_mul]; ring

/-- Scaling preserves each individual component on complex points,
including at zero. This holds at intersection and singular points too. -/
theorem paper_component_scaling {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes)
    {x : Fin 17 → ℂ} (hx : x∈zeroLocus I) (t : ℂ) : scaleState t x∈zeroLocus I := by
  intro p hp
  have z : universalStateOrbit I p=0 := by
    change p∈RingHom.ker (universalStateOrbit I).toRingHom; rwa [paper_component_orbit_kernel h]
  rw [←component_scale_eval hx,z,Polynomial.eval₂_zero]

/-- Every irreducible component of the actual cone contains its vertex. -/
theorem paper_component_vertex {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes) :
    (0 : Fin 17 → ℂ)∈zeroLocus I := by
  letI:=h.1.1
  have m : (zeroLocus I).Nonempty := by
    by_contra! empty
    have eq := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus I
    rw [empty] at eq
    exact h.1.1.ne_top (by simpa only [vanishingIdeal_empty] using eq.symm)
  obtain ⟨x,hx⟩:=m
  have z : scaleState 0 x=0 := by funext i; simp [scaleState,zero_pow (state_weight_pos i).ne']
  exact z ▸ paper_component_scaling h hx 0


end
end Ericksen.Plane
