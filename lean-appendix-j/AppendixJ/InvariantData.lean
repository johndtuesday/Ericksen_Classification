import AppendixJ.PunctureJacobian
import AppendixJ.PunctureSpans
import AppendixJ.RayRing

namespace Ericksen.AppendixJ
open MvPolynomial Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Conditions on the full polynomial cone. Tangency and the coordinate
commutators are needed only modulo the radical. -/
structure InvariantData (W : Ideal P) (B : Matrix (Fin 17) (Fin 3) P) : Prop where
  tangent : PreservesEquations (stateDeriv B) W.radical
  commutes : BracketEquations W.radical B
  weights : ColumnWeights B
  cover : BracketCover W

variable {W I Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    (H : InvariantData W B) (q : I ∈ W.minimalPrimes)
    (le : I ≤ Z) (m : MinimalPuncture (stateDeriv B) Z)
include H q

theorem InvariantData.component_stable : PreservesEquations (stateDeriv B) I := by
  apply H.tangent.component
  exact ⟨⟨q.1.1,q.1.1.radical_le_iff.mpr q.1.2⟩,
    fun _ h sub => q.2 ⟨h.1,Ideal.le_radical.trans h.2⟩ sub⟩

theorem InvariantData.component_brackets : BracketEquations I B :=
  H.commutes.restrict (q.1.1.radical_le_iff.mpr q.1.2)

noncomputable def InvariantData.fields : ComponentFields I B where
  D i := (H.component_stable q).induced (some i)
  E := (H.component_stable q).induced none
  columns := (H.component_stable q).spatial
  euler i := (H.component_stable q).coordinate i none
  hom := (H.component_stable q).scale_bracket H.weights
  br := (H.component_stable q).spatial_bracket (H.component_brackets q)

theorem InvariantData.select (pos : 0 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ Z : Ideal P, I ≤ Z ∧ MinimalPuncture (stateDeriv B) Z :=
  (H.component_stable q).select (positive_puncture q.1.1 pos)

include le m in
theorem InvariantData.polynomial_family : Nonempty (PolynomialFamily Z B) := by
  obtain ⟨A⟩ := m.equations
  exact ⟨A,m.stable.split_weight,H.weights,
    m.fixed H.weights ((H.component_brackets q).restrict le),
    fun x hx => H.cover x (zeroLocus_anti_mono (q.1.2.trans le) hx)⟩

omit H q in
theorem puncture_of_coordinate (prime : I.IsPrime) {i : Fin 17} (nz : X i ∉ I) :
    HasPuncture I := by
  by_contra empty
  apply nz
  rw [← prime.radical,← vanishingIdeal_zeroLocus_eq_radical]
  intro x hx
  have z : x = 0 := Classical.byContradiction fun ne => empty ⟨x,hx,ne⟩
  simp [z]

include m in
theorem InvariantData.minimal_on : (H.fields q).minimalOn Z := by
  intro J sub prime euler spatial off
  obtain ⟨i,_,nz⟩ := off
  let T := J.comap (Ideal.Quotient.mk I)
  letI := prime
  have hit : HasPuncture T := puncture_of_coordinate (Ideal.comap_isPrime _ _) (i := i) nz
  have stable : PreservesEquations (stateDeriv B) T := by
    apply (H.component_stable q).preimage
    rintro (_|j)
    · exact euler
    · exact spatial j
  exact (m.maximal T sub stable hit).le

end Ericksen.AppendixJ
