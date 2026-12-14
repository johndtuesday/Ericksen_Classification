import AppendixJ.JetCylinder
import AppendixJ.SectionComponent

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance] RingHom.ker_isPrime
local notation "P" => MvPolynomial (Fin 17) ℂ

def finiteIdeal (d : Fin 3 → ℂ) : Ideal P := Ideal.span (Set.range (ambient d))

theorem finite_le {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A) :
    finiteIdeal F.d ≤ F.relations := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ambient_needed F i

theorem contains {d : Fin 3 → ℂ} {I : Ideal P} (h : finiteIdeal d ≤ I) (i : Fin 700) :
    ambient d i ∈ I :=
  h (Ideal.subset_span (Set.mem_range_self i))

variable {d : Fin 3 → ℂ} {I : Ideal P} (h : finiteIdeal d ≤ I)
  {a : ℂ} (hit : cylinderPoint a ∈ zeroLocus I)
local notation "G" => Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit))

include h hit

/-- All ambient differentiations have already taken place. Thus the
identities persist in the local ring without a tangency assumption on
the chosen cuts. -/
theorem localized (i : Fin 700) :
    aeval (sectionCoordinates I a hit) (ambient d i) = 0 := by
  let f := (IsScalarTower.toAlgHom ℂ (P ⧸ I) G).comp (Ideal.Quotient.mkₐ ℂ I)
  have e : aeval (R := ℂ) (sectionCoordinates I a hit) = f := by
    ext j
    rw [aeval_X]
    rfl
  rw [e,AlgHom.comp_apply]
  have z : (Ideal.Quotient.mkₐ ℂ I) (ambient d i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (contains h i)
  rw [z,map_zero]

theorem cut (J : Ideal G) (i : Fin 700) :
    aeval (Ideal.Quotient.mkₐ ℂ J ∘ sectionCoordinates I a hit) (ambient d i) = 0 := by
  rw [← eval_map,localized h hit,map_zero]

/-- This includes nonreduced transverse intersections. -/
theorem normal_cut {n m : ℕ} (c : NormalSection n m) (i : Fin 700) :
    aeval (Ideal.Quotient.mkₐ ℂ (sectionIdeal c (sectionCoordinates I a hit)) ∘
      sectionCoordinates I a hit) (ambient d i) = 0 :=
  cut h hit _ i

end
end Ericksen.AppendixJ.Jet
