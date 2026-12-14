import Ericksen.QuotientFrameDerivations

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- To commute with a determining derivation on all state polynomials, it
suffices to check its seventeen coordinate readings. -/
theorem differential_state_evaluation (d : V) (i : Fin 3) (s : Fin 17 → A)
    (D : Derivation ℂ A A) (coordinates : ∀ j,D (s j)=aeval s
      (MvPolynomial.map Complex.ofRealHom (circuit d (geometricRhs d) i j))) (P : StateRing) :
    D (aeval s P)=aeval s (complexCircuitDerivative d i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [complexCircuitDerivative,derivation_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j h =>
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,map_add,h,coordinates,
      complexCircuitDerivative,mkDerivation_X]

/-- If the ambient coordinate laws hold, a seed that evaluates to zero in a
differential algebra also vanishes after every ordered determining word. -/
theorem differential_state_word (d : V) (s : Fin 17 → A) (D : Fin 3 → Derivation ℂ A A)
    (coordinates : ∀ i j,D i (s j)=aeval s
      (MvPolynomial.map Complex.ofRealHom (circuit d (geometricRhs d) i j)))
    (p : Poly 17) (zero : aeval s (MvPolynomial.map Complex.ofRealHom p)=0) (w : List (Fin 3)) :
    aeval s (MvPolynomial.map Complex.ofRealHom (word (circuit d (geometricRhs d)) w p))=0 := by
  induction w with
  | nil => exact zero
  | cons i u ih =>
    unfold word
    rw [←complex_circuit_derivative_map,←differential_state_evaluation d i s (D i) (coordinates i),ih,map_zero]

/-- A reduced complex differential algebra satisfying the finite seed and
coordinate equations defines a point of the original fully prolonged radical
ideal. This includes coordinate rings with zero divisors. -/
theorem differential_state_paper_ideal [IsReduced A] (d : V) (s : Fin 17 → A)
    (D : Fin 3 → Derivation ℂ A A)
    (coordinates : ∀ i j,D i (s j)=aeval s
      (MvPolynomial.map Complex.ofRealHom (circuit d (geometricRhs d) i j)))
    (seeds : ∀ p∈paperSeeds d,aeval s (MvPolynomial.map Complex.ofRealHom p)=0) :
    paperIdeal d ≤ RingHom.ker (aeval s : StateRing →ₐ[ℂ] A).toRingHom := by
  have base : prolongedPaperIdeal d ≤ RingHom.ker (aeval s : StateRing →ₐ[ℂ] A).toRingHom := by
    apply Ideal.span_le.mpr
    rintro q ⟨p,hp,w,rfl⟩
    exact differential_state_word d s D coordinates p (seeds p hp) w
  rintro q ⟨k,hk⟩
  have h : aeval s (q^k)=0 := base hk
  rw [map_pow] at h
  exact IsNilpotent.eq_zero ⟨k,h⟩

/-- The spatial determining fields on the entire compatibility coordinate
ring, including component intersections. -/
def paperFrameDerivative (d : V) (i : Fin 3) :=
  descendStateDerivation (paperIdeal d) (complexCircuitDerivative d i)
    (fun _ h => paper_ideal_differential d i h)

/-- The moving-frame commutator law on the whole radical quotient. -/
theorem paper_frame_bracket (d : V) (i j : Fin 3) (p : StateRing ⧸ paperIdeal d) :
    ⁅paperFrameDerivative d i,paperFrameDerivative d j⁆ p=
      ∑ k,Ideal.Quotient.mk (paperIdeal d) (MvPolynomial.map Complex.ofRealHom (bracketPoly i j k))
        * paperFrameDerivative d k p := by
  obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective p
  have h:=Ideal.Quotient.eq_zero_iff_mem.mpr (frame_commutator_mod_paper d i j P)
  rw [map_sub,sub_eq_zero,map_sum] at h
  simpa only [paperFrameDerivative,Derivation.commutator_apply,descend_state_derivation_mk,map_mul] using h

end
end Ericksen.Plane
