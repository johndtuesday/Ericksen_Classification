import AppendixJ.SecondReadings
import AppendixJ.LabelChange

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 1800000
open MvPolynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

theorem LabelFrame.range_le (S : Subalgebra ℂ A)
    (b : ∀ k, F.b k ∈ S) (q : ∀ i k, F.D i (F.b k) ∈ S)
    (t : ∀ i j k, F.D i (F.D j (F.b k)) ∈ S) : F.read.range ≤ S := by
  rw [read,← Algebra.adjoin_range_eq_range_aeval]
  apply Algebra.adjoin_le
  rintro _ ⟨k,rfl⟩
  fin_cases k <;> first | exact b _ | exact q _ _ | exact t _ _ _

theorem LabelFrame.change_range_le (rev : Bool) :
    (F.change rev).read.range ≤ F.read.range := by
  apply LabelFrame.range_le
  · intro k
    cases rev <;> fin_cases k <;>
      first | exact F.b_mem _ | exact F.read.range.neg_mem (F.b_mem _)
  · intro i k
    change ((F.D (changeAxis rev i)).toLinearMap.toAddMonoidHom ∘ changeNine rev F.b) k ∈ _
    rw [changeNine_map]
    cases rev <;> fin_cases k <;>
      first | exact F.db_mem _ _ | exact F.read.range.neg_mem (F.db_mem _ _)
  · intro i j k
    let L := (F.D (changeAxis rev i)).toLinearMap.comp (F.D (changeAxis rev j)).toLinearMap
    change (L.toAddMonoidHom ∘ changeNine rev F.b) k ∈ _
    rw [changeNine_map]
    cases rev <;> fin_cases k <;>
      first | exact F.ddb_mem _ _ _ | exact F.read.range.neg_mem (F.ddb_mem _ _ _)

theorem LabelFrame.change_twice (rev : Bool) : (F.change rev).change rev = F := by
  have inv {B : Type} (v : Fin 3 → B) : (v ∘ changeAxis rev) ∘ changeAxis rev = v :=
    funext fun i => congrArg v (changeAxis_twice rev i)
  cases F
  simp only [change,inv,changeNine_twice]

theorem LabelFrame.change_range (rev : Bool) :
    (F.change rev).read.range = F.read.range := by
  refine le_antisymm (F.change_range_le rev) ?_
  simpa only [F.change_twice] using (F.change rev).change_range_le rev

theorem LabelFrame.change_full (rev : Bool) (h : F.full) : (F.change rev).full := by
  unfold full at *
  rwa [← AlgHom.range_eq_top,F.change_range,AlgHom.range_eq_top]

def LabelFrame.presentation (h : F.full) :
    (MvPolynomial (Fin 17) ℂ ⧸ F.relations) ≃ₐ[ℂ] A :=
  Ideal.quotientKerAlgEquivOfSurjective (f := F.read) h

theorem LabelFrame.relations_prime [IsDomain A] : F.relations.IsPrime :=
  RingHom.ker_isPrime _

theorem LabelFrame.at_point (χ : A →ₐ[ℂ] ℂ) :
    χ ∘ F.slots ∈ zeroLocus F.relations := by
  have e : (χ.comp F.read).toRingHom = eval (χ ∘ F.slots) := by
    ext i <;> simp [read]
  intro p hp
  rw [← e]
  change χ (F.read p) = 0
  rw [show F.read p = 0 from hp,map_zero]

end
end Ericksen.AppendixJ
