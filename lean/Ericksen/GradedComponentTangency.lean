import Ericksen.RadicalDifferentialIdeal
import Ericksen.ComponentOrbitGrading
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility

/-- In a reduced Noetherian affine ring a minimal component admits a
single separator outside its prime that annihilates its ideal modulo J.
This form is stated directly for a radical ideal in the ambient ring. -/
theorem minimal_prime_separator {A : Type*} [CommRing A] [IsNoetherianRing A] {J P : Ideal A}
    (rad : J.IsRadical) (h : P∈J.minimalPrimes) :
    ∃ b : A,b∉P ∧ ∀ a∈P,a*b∈J := by
  classical
  letI:=h.1.1
  let T:=(Ideal.finite_minimalPrimes_of_isNoetherianRing A J).toFinset.erase P
  have ex (Q : Ideal A) (hq : Q∈T) : ∃ b∈Q,b∉P := by
    obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hq
    have m : Q∈J.minimalPrimes := (Set.Finite.mem_toFinset _).mp mem
    exact SetLike.not_le_iff_exists.mp (fun sub => ne (le_antisymm sub (h.2 m.1 sub)))
  let choice (Q : Ideal A) := if hq : Q∈T then (ex Q hq).choose else 1
  have prop (Q) (hq : Q∈T) : choice Q∈Q ∧ choice Q∉P := by
    simpa only [choice,dif_pos hq] using (ex Q hq).choose_spec
  refine ⟨∏ Q∈T,choice Q,fun bad => ?_,?_⟩
  · obtain ⟨Q,hQ,hbad⟩:=Ideal.IsPrime.prod_mem_iff.mp bad
    exact (prop Q hQ).2 hbad
  · intro a ha
    rw [←rad.radical,←Ideal.sInf_minimalPrimes]
    apply Submodule.mem_sInf.mpr
    intro Q hQ
    by_cases eq : Q=P
    · exact eq ▸ P.mul_mem_right _ ha
    · have mem : Q∈T := Finset.mem_erase.mpr ⟨eq,(Set.Finite.mem_toFinset _).mpr hQ⟩
      letI := hQ.1.1
      exact Ideal.mul_mem_left (Q : Ideal A) _ (Ideal.IsPrime.prod_mem_iff.mpr ⟨Q,mem,(prop Q mem).1⟩)

/-- Preservation of a radical ideal by a derivation implies preservation of
every minimal prime separately, including at component intersections. -/
theorem differential_component_stable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (D : Derivation K A A) {J P : Ideal A} (rad : J.IsRadical)
    (stable : ∀ x∈J,D x∈J) (h : P∈J.minimalPrimes) {a : A} (ha : a∈P) : D a∈P := by
  obtain ⟨b,hb,ann⟩:=minimal_prime_separator rad h
  have diff:=h.1.2 (stable _ (ann a ha))
  rw [D.leibniz] at diff
  have prod : b*D a∈P := (P.add_mem_iff_right (P.mul_mem_right (D b) ha)).mp diff
  exact (h.1.1.mem_or_mem prod).resolve_left hb

/-- The three actual complex determining fields are tangent to each minimal
component of the paper ideal in the ideal-theoretic sense. -/
theorem paper_component_differential (d : V) {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes)
    (i : Fin 3) {p : StateRing} (hp : p∈I) : complexCircuitDerivative d i p∈I :=
  differential_component_stable _ (Ideal.radical_isRadical _) (fun _ h => paper_ideal_differential d i h) h hp

/-- At every complex point of an irreducible component all directional
derivatives of its equations vanish along each of the three determining fields. -/
theorem paper_component_tangent_at (d : V) {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes)
    {x : Fin 17 → ℂ} (hx : x∈zeroLocus I) (p : StateRing) (hp : p∈I) (i : Fin 3) :
    eval x (complexCircuitDerivative d i p)=0 := hx _ (paper_component_differential d h i hp)

end
end Ericksen.Plane
