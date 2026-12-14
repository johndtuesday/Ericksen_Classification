import AppendixJ.HomogeneousRows
import AppendixJ.AlgebraicContact
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Ericksen.AppendixJ
open IsLocalRing MvPolynomial

/-- An invertible pivot matrix allows the solved coordinates to be recovered
modulo an arbitrary ideal, including the ideal of higher-order errors. -/
theorem pivot_readings_mem {R : Type*} [CommRing R] {k : ℕ}
    (H : Ideal R) (M : Matrix (Fin k) (Fin k) R) (pivot : IsUnit M.det)
    (v : Fin k → R) (rows : ∀ i, (M.mulVec v) i ∈ H) : ∀ i, v i ∈ H := by
  let q := Ideal.Quotient.mk H
  have inv := ((Matrix.isUnit_iff_isUnit_det M).mpr pivot).map q.mapMatrix
  have eq : (M.map q).mulVec (q ∘ v) = (M.map q).mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    rw [← RingHom.map_mulVec]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (rows i)
  have zero := Matrix.mulVec_injective_of_isUnit inv eq
  exact fun i => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun zero i)

/-- The seven solved normal slots, and the six free ones in the order of the
square witnesses. The two remaining transverse slots 2 and 4 are the cuts. -/
def ordinarySolvedSlots : Fin 7 → Fin 17 := ![3,5,8,10,12,14,16]

def ordinaryFreeSlots : Fin 6 → Fin 17 := ![13,9,6,11,7,15]

/-- In the cut ring the first slot tracks the mixing angle, the second fixes
scale, and slots 2 and 4 vanish. The seven independent linear rows then
generate the entire normal ideal from the six free readings by Nakayama. -/
theorem ordinary_free_generate {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (z : Fin 17 → B) (zero : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 4 = 0)
    (M : Matrix (Fin 7) (Fin 7) B) (pivot : IsUnit M.det)
    (rows : ∀ i, (M.mulVec (z ∘ ordinarySolvedSlots)) i ∈
      Ideal.span (Set.range (z ∘ ordinaryFreeSlots)) ⊔ maximalIdeal B * Ideal.span (Set.range z)) :
    Ideal.span (Set.range (z ∘ ordinaryFreeSlots)) = Ideal.span (Set.range z) := by
  let J := Ideal.span (Set.range z)
  let W := Ideal.span (Set.range (z ∘ ordinaryFreeSlots))
  have free (j : Fin 6) : z (ordinaryFreeSlots j) ∈ W := Ideal.subset_span ⟨j,rfl⟩
  have solved := pivot_readings_mem (W ⊔ maximalIdeal B * J) M pivot _ rows
  apply le_antisymm (Ideal.span_mono (Set.range_comp_subset_range _ _))
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B) (IsNoetherian.noetherian _)
    (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have f (j : Fin 6) := (show W ≤ W ⊔ maximalIdeal B * J from le_sup_left) (free j)
  have g (j : Fin 7) := solved j
  fin_cases i <;> first
    | exact f 0 | exact f 1 | exact f 2 | exact f 3 | exact f 4 | exact f 5
    | exact g 0 | exact g 1 | exact g 2 | exact g 3 | exact g 4 | exact g 5 | exact g 6
    | simp [zero.1, zero.2.1, zero.2.2.1, zero.2.2.2]

/-- Algebraic replacement for the analytic isolation input on the ordinary
relative chart. The certificate supplies its actual quadratic rows and power
memberships. Cubic terms and variation of quadratic coefficients are allowed
in the joint error ideal m J². -/
theorem ordinary_transverse_nilpotent {B : Type*} [CommRing B] [Algebra ℂ B]
    [IsLocalRing B] [IsNoetherianRing B] {k : ℕ}
    (a : ℂ) (z : Fin 17 → B) (zero : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 4 = 0)
    (M : Matrix (Fin 7) (Fin 7) B) (pivot : IsUnit M.det)
    (linearRows : ∀ i, (M.mulVec (z ∘ ordinarySolvedSlots)) i ∈
      Ideal.span (Set.range (z ∘ ordinaryFreeSlots)) ⊔ maximalIdeal B * Ideal.span (Set.range z))
    (Q : Fin k → MvPolynomial (Fin 6) ℂ)
    (hom : ∀ i, (Q i).IsHomogeneous 2)
    (quadraticRows : ∀ i, aeval (z ∘ ordinaryFreeSlots) (Q i) ∈ maximalIdeal B * Ideal.span (Set.range z)^2)
    (powers : PowerWitness (Set.range Q) (ordinaryReadings a) (fun _ => 2)) :
    IsNilpotent (Ideal.span (Set.range z)) := by
  apply normal_nilpotent_of_homogeneous_rows (z ∘ ordinaryFreeSlots) _
    (ordinary_free_generate z zero M pivot linearRows) (Set.range Q)
  · rintro _ ⟨i,rfl⟩
    exact ⟨2,hom i,quadraticRows i⟩
  · intro v hv
    exact ordinaryReadings_separate a v (readings_vanish powers v hv)

end Ericksen.AppendixJ
