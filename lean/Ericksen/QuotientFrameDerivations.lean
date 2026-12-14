import Ericksen.StateEulerDerivation

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility

/-- A derivation preserving an ideal descends to a derivation on its
coordinate ring. Both the base-linear and Leibniz laws descend. -/
def descendStateDerivation {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (I : Ideal A) (D : Derivation K A A) (stable : ∀ a∈I,D a∈I) : Derivation K (A ⧸ I) (A ⧸ I) :=
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.comp D.toLinearMap
  let h : I.restrictScalars K ≤ LinearMap.ker f := fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (stable a ha)
  Derivation.mk' ((I.restrictScalars K).liftQ f h) (by
    intro x y
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I (D (a*b))=Ideal.Quotient.mk I a*Ideal.Quotient.mk I (D b)+
      Ideal.Quotient.mk I b*Ideal.Quotient.mk I (D a)
    rw [D.leibniz]; simp [smul_eq_mul])

/-- The descended derivation differentiates any polynomial representative. -/
theorem descend_state_derivation_mk {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (I : Ideal A) (D : Derivation K A A) (stable : ∀ a∈I,D a∈I) (p : A) :
    descendStateDerivation I D stable (Ideal.Quotient.mk I p)=Ideal.Quotient.mk I (D p) := rfl

private theorem frame_defect_coordinate (d : V) (i j : Fin 3) (k : Fin 17) :
    (⁅complexCircuitDerivative d i,complexCircuitDerivative d j⁆ (X k)-
      ∑ a,MvPolynomial.map Complex.ofRealHom (bracketPoly i j a)*complexCircuitDerivative d a (X k))∈paperIdeal d := by
  let F:=circuit d (geometricRhs d)
  let p:=defect F bracketPoly i j k
  have seed : p∈paperSeeds d := Or.inr ⟨i,j,k,rfl⟩
  have gen : MvPolynomial.map Complex.ofRealHom p∈paperIdeal d :=
    Ideal.le_radical (Ideal.subset_span ⟨p,seed,([] : List (Fin 3)),rfl⟩ : MvPolynomial.map Complex.ofRealHom p∈prolongedPaperIdeal d)
  unfold p defect F at gen
  rw [map_sub,map_sub,map_sum] at gen
  simp only [map_mul,←complex_circuit_derivative_map] at gen
  simpa only [Derivation.commutator_apply,complexCircuitDerivative,mkDerivation_X] using gen

/-- The spatial commutator equals the bracket combination on every
polynomial modulo the paper ideal, beyond the seventeen coordinate tests. -/
theorem frame_commutator_mod_paper (d : V) (i j : Fin 3) (p : StateRing) :
    (⁅complexCircuitDerivative d i,complexCircuitDerivative d j⁆ p-
      ∑ a,MvPolynomial.map Complex.ofRealHom (bracketPoly i j a)*complexCircuitDerivative d a p)∈paperIdeal d := by
  let B : Derivation ℂ StateRing StateRing := ∑ a,MvPolynomial.map Complex.ofRealHom (bracketPoly i j a) • complexCircuitDerivative d a
  let D:=⁅complexCircuitDerivative d i,complexCircuitDerivative d j⁆-B
  have evalB (q : StateRing) : B q=∑ a,MvPolynomial.map Complex.ofRealHom (bracketPoly i j a)*complexCircuitDerivative d a q := by
    have on (T : Finset (Fin 3)) : (∑ a∈T,MvPolynomial.map Complex.ofRealHom (bracketPoly i j a) • complexCircuitDerivative d a) q=
        ∑ a∈T,MvPolynomial.map Complex.ofRealHom (bracketPoly i j a)*complexCircuitDerivative d a q := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [ha,ih,Derivation.add_apply,Derivation.smul_apply]
    exact on _
  rw [←evalB]; change D p∈paperIdeal d
  have coord (k : Fin 17) : D (X k)∈paperIdeal d := by
    change _-B _∈_; rw [evalB]; exact frame_defect_coordinate d i j k
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q h k => exact (D.map_add p q).symm ▸ (paperIdeal d).add_mem h k
  | mul_X p k h =>
    rw [D.leibniz]; exact (paperIdeal d).add_mem ((paperIdeal d).mul_mem_left _ (coord k)) ((paperIdeal d).mul_mem_left _ h)

/-- The three determining derivations on a minimal component's coordinate ring. -/
def componentFrameDerivative {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes) (i : Fin 3) :=
  descendStateDerivation I (complexCircuitDerivative d i) (fun _ hp => paper_component_differential d h i hp)

/-- The Euler derivation on that same coordinate ring. -/
def componentEulerDerivative {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes) :=
  descendStateDerivation I complexStateEuler (fun _ hp => paper_component_euler h hp)

/-- On each irreducible component the descended commutator obeys the
moving-frame bracket law for every regular function in its coordinate ring. -/
theorem component_frame_bracket {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes)
    (i j : Fin 3) (x : StateRing ⧸ I) :
    ⁅componentFrameDerivative h i,componentFrameDerivative h j⁆ x=
      ∑ a,Ideal.Quotient.mk I (MvPolynomial.map Complex.ofRealHom (bracketPoly i j a))*componentFrameDerivative h a x := by
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
  have eq:=Ideal.Quotient.eq_zero_iff_mem.mpr (h.1.2 (frame_commutator_mod_paper d i j p))
  rw [map_sub,sub_eq_zero,map_sum] at eq
  simpa only [Derivation.commutator_apply,componentFrameDerivative,descend_state_derivation_mk,map_sub,map_mul] using eq

/-- The Euler bracket is the spatial derivation on each component's quotient. -/
theorem component_euler_bracket {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes) (i : Fin 3) :
    ⁅componentEulerDerivative h,componentFrameDerivative h i⁆=componentFrameDerivative h i := by
  ext x
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
  have eq:=congrArg (fun D : Derivation ℂ StateRing StateRing => Ideal.Quotient.mk I (D p)) (state_euler_determining_bracket d i)
  simpa only [Derivation.commutator_apply,componentEulerDerivative,componentFrameDerivative,descend_state_derivation_mk,map_sub] using eq

end
end Ericksen.Plane
