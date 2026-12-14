import AppendixJ.ClaspQuadratics
import AppendixJ.ClaspProofC056
import AppendixJ.ClaspProofC057
import AppendixJ.ClaspProofC178
import AppendixJ.ClaspProofC592
import AppendixJ.ClaspProofC677
import AppendixJ.ClaspProofC681

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (source PivotGraph)

theorem all_cubics (i : Fin 21) (h : outstanding i) :
    VerifiedAt (source i) 3 (source i).cubic := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact third56
  · exact third57
  · exact third178
  · exact third592
  · exact third677
  · exact third681

theorem cubic_values (b : Place s u a) (H : PivotGraph s u a)
    (i : Fin 21) (h : outstanding i) : CubicValue H (source i) :=
  cubic b H _ (plane_checks i h).1 (all_cubics i h)

theorem values (b : Place s u a) (H : PivotGraph s u a) : OpenValues H := by
  have sub : ∀ i : Fin 21, quadraticNeeded i → outstanding i := by decide +kernel
  exact ⟨fun i h => quadratic_values b H i (sub i h),cubic_values b H⟩

/-- The twenty-one corrected equations are compared on the same graph.
The root is arbitrary throughout the argument. -/
theorem comparison (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1) : Axial.Comparison s u a := by
  obtain ⟨d,loss⟩ := Plus.at_collision spec eq ua
  obtain ⟨H,e⟩ := Axial.pivot_graph d loss
  have b := position spec hu eq ua
  exact compare_all b H e (values b H)

theorem task : Axial.Task :=
  fun _ hu ne _ ua => comparison (simple_square hu ne) hu rfl ua

theorem binary (hu : 0 < u) (ne : u ≠ 1) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) :
    Plus.BinaryTest s u a :=
  Axial.positive_collision task hu ne eq ua

/-- The local bound includes the exceptional roots of the auxiliary
denominators. It requires only the collision and incidence hypotheses. -/
theorem local_bound (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1)
    {I : Ideal (Poly 17)} [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 :=
  Axial.component_bound spec hu eq ua (comparison spec hu eq ua) inc hit

end
end Ericksen.AppendixJ.Contact
