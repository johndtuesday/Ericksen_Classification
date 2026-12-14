import Ericksen.AmbientCompatibilityCone
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility

/-- A derivation over a characteristic-zero field that preserves an ideal
preserves its radical. Powers are removed using Leibniz and invertible integers. -/
theorem differential_radical_stable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (I : Ideal A) (stable : ∀ x∈I,D x∈I) {x : A} (hx : x∈I.radical) :
    D x∈I.radical := by
  obtain ⟨n,mem⟩:=hx
  let y:=D x
  have power (j : ℕ) : D (y^j)*y=(j:A)*y^j*D y := by
    cases j with
    | zero => simp
    | succ j => rw [D.leibniz_pow]; simp only [Nat.succ_sub_one,nsmul_eq_mul,smul_eq_mul,pow_succ]; ring
  have drop (m : ℕ) : ∀ j : ℕ,x^m*y^j∈I → y^(j+2*m)∈I := by
    induction m with
    | zero => intro j h; simpa using h
    | succ m ih =>
      intro j h
      have diff:=I.mul_mem_right y (stable _ h)
      have cancel:=I.mul_mem_left ((j:A)*D y) h
      have identity : D (x^(m+1)*y^j)*y-(j:A)*D y*(x^(m+1)*y^j)=
          ((m+1:ℕ):A)*(x^m*y^(j+2)) := by
        rw [D.leibniz]
        simp only [smul_eq_mul,add_mul]
        rw [mul_assoc (x^(m+1)) (D (y^j)) y,power,D.leibniz_pow]
        simp only [Nat.add_one_sub_one,nsmul_eq_mul,smul_eq_mul,y,pow_succ]
        ring
      have coeff : ((m+1:ℕ):A)*(x^m*y^(j+2))∈I := identity ▸ I.sub_mem diff cancel
      have unit : IsUnit ((m+1:ℕ):A) := by
        have hK : IsUnit ((m+1:ℕ):K) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero m)
        simpa using hK.map (algebraMap K A)
      have next : x^m*y^(j+2)∈I := (I.unit_mul_mem_iff_mem unit).mp coeff
      convert ih (j+2) next using 1; congr 1; omega
  refine ⟨0+2*n,drop n 0 (by simpa using mem)⟩

/-- Complexification of the actual polynomial determining derivation. -/
def complexCircuitDerivative (d : V) (i : Fin 3) :
    Derivation ℂ (MvPolynomial (Fin 17) ℂ) (MvPolynomial (Fin 17) ℂ) :=
  mkDerivation ℂ (fun j => MvPolynomial.map Complex.ofRealHom (circuit d (geometricRhs d) i j))

/-- Complexifying coefficients commutes with each determining derivative. -/
theorem complex_circuit_derivative_map (d : V) (i : Fin 3) (p : Poly 17) :
    complexCircuitDerivative d i (MvPolynomial.map Complex.ofRealHom p)=
      MvPolynomial.map Complex.ofRealHom (act (circuit d (geometricRhs d)) i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [complexCircuitDerivative,act,derivation_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,map_X,Derivation.leibniz,smul_eq_mul,map_add,hp]
    simp [complexCircuitDerivative,act]

/-- The ordinary prolonged ideal is a differential ideal. Prefixing a word
supplies each differentiated generator; Leibniz handles its arbitrary multiples. -/
theorem prolonged_ideal_differential (d : V) (i : Fin 3) {q : MvPolynomial (Fin 17) ℂ}
    (hq : q∈prolongedPaperIdeal d) : complexCircuitDerivative d i q∈prolongedPaperIdeal d := by
  induction hq using Submodule.span_induction with
  | mem p h =>
    obtain ⟨p,hp,s,rfl⟩ := h
    rw [complex_circuit_derivative_map]
    exact Ideal.subset_span ⟨p,hp,i::s,rfl⟩
  | zero => simp
  | add p q _ _ hp hq => simpa only [map_add] using (prolongedPaperIdeal d).add_mem hp hq
  | smul c p h hp =>
    change complexCircuitDerivative d i (c*p)∈_
    rw [Derivation.leibniz]
    exact (prolongedPaperIdeal d).add_mem ((prolongedPaperIdeal d).mul_mem_left _ hp)
      ((prolongedPaperIdeal d).mul_mem_right _ h)

/-- The radical in the original Appendix G definition is invariant under
all three complex determining derivations. -/
theorem paper_ideal_differential (d : V) (i : Fin 3) {p : MvPolynomial (Fin 17) ℂ}
    (hp : p∈paperIdeal d) : complexCircuitDerivative d i p∈paperIdeal d :=
  differential_radical_stable _ (prolongedPaperIdeal d) (fun _ h => prolonged_ideal_differential d i h) hp

end
end Ericksen.Plane
