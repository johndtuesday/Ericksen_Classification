import AppendixJ.ArcsPlane
import AppendixJ.ArcsOrder
import AppendixJ.ArcsMid056_0
import AppendixJ.ArcsView056_2
import AppendixJ.ArcsView056_3
import AppendixJ.ArcsView056_4
import AppendixJ.ArcsMid057_0
import AppendixJ.ArcsView057_2
import AppendixJ.ArcsView057_3
import AppendixJ.ArcsView057_4
import AppendixJ.ArcsMid178_0
import AppendixJ.ArcsMid178_1
import AppendixJ.ArcsMid178_2
import AppendixJ.ArcsMid178_3
import AppendixJ.ArcsMid178_4
import AppendixJ.ArcsMid592_0
import AppendixJ.ArcsView592_2
import AppendixJ.ArcsView592_3
import AppendixJ.ArcsView592_4
import AppendixJ.ArcsMid677_0
import AppendixJ.ArcsView677_2
import AppendixJ.ArcsView677_3
import AppendixJ.ArcsView677_4
import AppendixJ.ArcsMid681_0
import AppendixJ.ArcsView681_2
import AppendixJ.ArcsView681_3
import AppendixJ.ArcsView681_4

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (PivotGraph source extend Entry)
def outstanding (i : Fin 21) : Prop := i = 7 ∨ i = 8 ∨ i = 14 ∨ i = 18 ∨ i = 19 ∨ i = 20
instance (i : Fin 21) : Decidable (outstanding i) := by unfold outstanding; infer_instance

def quadraticNeeded (i : Fin 21) : Prop := i = 7 ∨ i = 8 ∨ i = 18 ∨ i = 19 ∨ i = 20
instance (i : Fin 21) : Decidable (quadraticNeeded i) := by unfold quadraticNeeded; infer_instance

theorem cubic_indices :
    (((List.finRange 21).filter fun i => decide (outstanding i)).map fun i => (source i).index) =
      [56, 57, 178, 592, 677, 681] := by decide +kernel

theorem quadratic_indices :
    (((List.finRange 21).filter fun i => decide (quadraticNeeded i)).map fun i => (source i).index) =
      [56, 57, 592, 677, 681] := by decide +kernel

theorem complete_indices :
    (((List.finRange 21).filter fun i => !decide (outstanding i)).map fun i => (source i).index) =
      [3, 13, 24, 32, 41, 44, 53, 80, 97, 113, 130, 156, 181, 182, 298] := by decide +kernel

theorem plane_checks (i : Fin 21) (h : outstanding i) : PlaneChecks (source i) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨flat56,smallCube56,left56,right56⟩
  · exact ⟨flat57,smallCube57,left57,right57⟩
  · exact ⟨flat178,smallCube178,left178,right178⟩
  · exact ⟨flat592,smallCube592,left592,right592⟩
  · exact ⟨flat677,smallCube677,left677,right677⟩
  · exact ⟨flat681,smallCube681,left681,right681⟩

theorem planes (b : Place s u a) (H : PivotGraph s u a) (i : Fin 21)
    (h : outstanding i) : PlaneValues H (source i) :=
  checked_plane b H i (plane_checks i h)

theorem known_quadratic (b : Place s u a) (H : PivotGraph s u a) (i : Fin 21)
    (h : outstanding i) (skip : ¬ quadraticNeeded i) : QuadValue H (source i) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (skip (by decide)).elim
  · exact (skip (by decide)).elim
  · exact checked_quad b H Axial.source178 flat178 second178
  · exact (skip (by decide)).elim
  · exact (skip (by decide)).elim
  · exact (skip (by decide)).elim

end
end Ericksen.AppendixJ.ArcJet
