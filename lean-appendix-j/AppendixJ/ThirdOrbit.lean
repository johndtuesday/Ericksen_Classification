import AppendixJ.ThirdFirst0
import AppendixJ.ThirdFirst1
import AppendixJ.ThirdFirst2

namespace Ericksen.AppendixJ.Third
noncomputable section
open MvPolynomial
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 290000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "R" => Polynomial ℂ

variable (m : Fin 3) (a b : ℂ)

def rayFrame (d : Fin 3 → ℂ) (sp : SimpleRuler (d 0) (d 1) (d 2)) : LabelFrame R where
  d := d
  simple := sp
  D := rayD m a b
  b := rayB m a b
  first := by
    fin_cases m
    · exact ray_jet0 d a b
    · exact ray_jet1 d a b
    · exact ray_jet2 d a b
  bracket := ray_bracket m a b

theorem ray_read (d : Fin 3 → ℂ) (sp : SimpleRuler (d 0) (d 1) (d 2)) :
    (rayFrame m a b d sp).read = orbitPolynomial (cylinderState m a b) := by
  let G := rayFrame m a b d sp
  ext i : 1
  rw [LabelFrame.read,aeval_X,orbitPolynomial_X,← cylinder_slots]
  exact G.orbit_readings (χ := AlgHom.id ℂ R) (b := cylinderBrackets m a b)
    (r := cylinderRates m a b) (fun _ => rfl) (ray_action m a b) i

/-- A hit on the cylinder gives the full differential orbit in the
component. The frame equations determine all higher readings, so
nothing has to be assumed about derivatives at the point of contact. -/
theorem orbit_of_hit {I : Ideal P} (F : LabelFrame (P ⧸ I))
    (slots : ∀ k, F.slots k = Ideal.Quotient.mkₐ ℂ I (X k))
    (graded : GradedCone I) (hit : cylinderState m a b ∈ zeroLocus I) :
    F.cyl m a b := by
  let x := cylinderState m a b
  let G := rayFrame m a b F.d F.simple
  let χ := Ideal.Quotient.liftₐ I (orbitPolynomial x)
    (fun _ h => orbitPolynomial_hit x graded hit h)
  have eq : F.read = Ideal.Quotient.mkₐ ℂ I := by
    ext k
    exact (aeval_X _ _).trans (slots k)
  have comp (p : P) : χ (F.read p) = G.read p := by
    rw [eq,show G.read = orbitPolynomial x from ray_read m a b _ _]
    rfl
  refine ⟨χ,?_,?_⟩
  · intro j
    have r := comp (X (Fin.castAdd 2 (Fin.castAdd 6 j)))
    simp only [LabelFrame.read,aeval_X,LabelFrame.slots,Fin.append_left] at r
    exact r
  · intro i f
    have full : Function.Surjective F.read := eq.symm ▸ Ideal.Quotient.mkₐ_surjective ℂ I
    obtain ⟨p,rfl⟩ := full f
    rw [← Jet.read_spatial,comp,comp]
    exact (Jet.read_spatial G i p).trans (ray_action m a b i (G.read p))

end
end Ericksen.AppendixJ.Third
