import Ericksen.CyclicStateJets

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- The original bracket polynomials read the signed coordinates of the
leading block, with coincident directions giving zero. -/
theorem bracket_polynomial_slots (i j k : Fin 3) :
    bracketPoly i j k = coeff (fun a=> (X (into17 (into15 a)) : Poly 17)) i j k := by
  fin_cases i <;> fin_cases j <;> simp [bracketPoly,Frame.coeff]

/-- Signed bracket readout commutes with additive maps of its coefficient group. -/
theorem map_bracket_reading {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (v : Fin 9 → M) (i j k : Fin 3) :
    f (coeff v i j k) = coeff (f ∘ v) i j k := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact map_zero f | exact map_neg f _

/-- The bracket identity in the original coordinate ring, expressed entirely
in the nine bracket readings. -/
theorem quotient_bracket_polynomial (d : V) (i j k : Fin 3) :
    Ideal.Quotient.mk (paperIdeal d) (MvPolynomial.map Complex.ofRealHom (bracketPoly i j k)) =
    coeff (quotientBracketReadings d) i j k := by
  rw [bracket_polynomial_slots]
  let f := (Ideal.Quotient.mk (paperIdeal d)).comp (MvPolynomial.map Complex.ofRealHom)
  apply (map_bracket_reading f.toAddMonoidHom _ i j k).trans
  congr 1
  funext a
  change Ideal.Quotient.mk _ (MvPolynomial.map _ (X _))=_
  simp [quotientBracketReadings]

/-- Evaluation of a relabeled bracket polynomial gives the corresponding
original bracket class. -/
theorem cycle_quotient_bracket_polynomial (d : V) (i j k : Fin 3) :
    aeval (cycleQuotientState d) (MvPolynomial.map Complex.ofRealHom (bracketPoly i j k)) =
    coeff (quotientBracketReadings d) (Spectrum.nextIndex i) (Spectrum.nextIndex j) (Spectrum.nextIndex k) := by
  rw [bracket_polynomial_slots,←cycle_bracket_coeff]
  let f := (aeval (cycleQuotientState d) : StateRing →ₐ[ℂ] _).toRingHom.comp (MvPolynomial.map Complex.ofRealHom)
  apply (map_bracket_reading f.toAddMonoidHom _ i j k).trans
  congr 1
  funext a
  change aeval (cycleQuotientState d) (MvPolynomial.map _ (X _))=_
  rw [map_X,aeval_X]
  exact (cycle_state_blocks ..).1 a

/-- The three cyclic quotient derivations have exactly the recomputed bracket
coefficients on every regular function. -/
theorem cycle_quotient_commutator (d : V) (i j : Fin 3) (z : StateRing ⧸ paperIdeal d) :
    ⁅paperFrameDerivative d (Spectrum.nextIndex i),paperFrameDerivative d (Spectrum.nextIndex j)⁆ z =
      ∑ k,aeval (cycleQuotientState d) (MvPolynomial.map Complex.ofRealHom (bracketPoly i j k)) *
        paperFrameDerivative d (Spectrum.nextIndex k) z := by
  have perm (f : Fin 3 → StateRing ⧸ paperIdeal d) :
      (∑ k,f k) = ∑ k,f (Spectrum.nextIndex k) := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    change f 0+f 1+f 2=f 1+f 2+f 0
    ac_rfl
  rw [paper_frame_bracket]
  simp only [quotient_bracket_polynomial,cycle_quotient_bracket_polynomial]
  exact perm (fun k=>Frame.coeff (quotientBracketReadings d) (Spectrum.nextIndex i) (Spectrum.nextIndex j) k *
    paperFrameDerivative d k z)

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The coordinate chain rule and the bracket law eliminate all commutator
defect seeds, including their original signs and derivative order. -/
theorem differential_state_defect (d : V) (s : Fin 17 → A) (D : Fin 3 → Derivation ℂ A A)
    (coordinates : ∀ i j,D i (s j)=aeval s
      (MvPolynomial.map Complex.ofRealHom (circuit d (geometricRhs d) i j)))
    (brackets : ∀ i j z,⁅D i,D j⁆ z=∑ a,aeval s
      (MvPolynomial.map Complex.ofRealHom (bracketPoly i j a))*D a z)
    (i j : Fin 3) (k : Fin 17) :
    aeval s (MvPolynomial.map Complex.ofRealHom (defect (circuit d (geometricRhs d)) bracketPoly i j k))=0 := by
  simp only [defect,map_sub,map_sum,map_mul,←complex_circuit_derivative_map,
    ←differential_state_evaluation d _ s _ (coordinates _),←coordinates]
  exact sub_eq_zero.mpr (brackets i j (s k))

end
end Ericksen.Plane
