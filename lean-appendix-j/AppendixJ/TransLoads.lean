import AppendixJ.PencilCorrection
import AppendixJ.PencilRead0
import AppendixJ.PencilRead1
import AppendixJ.PencilPlane

namespace Ericksen.AppendixJ.Transverse
open Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000
variable {s u a : ℂ}

theorem plane_direction (s u a x t : ℂ) :
    direction s u a (collisionPlane a x t) = Pencil.plane (gap s u) a x 0 t :=
  Pencil.on_plane _ rfl rfl rfl rfl

theorem quiet (m a x t : ℂ) : Quiet (Pencil.plane m a x 0 t) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem load40 (c : Chart s u a) (x t : ℂ) :
    quad a (direction s u a (collisionPlane a x t)) (firstList (metric s u) 40) =
      Pencil.rn40 (gap s u) (ratio s u) a x 0 t := by
  rw [plane_direction]
  change quad a _ (condition s u 33) = _
  rw [Pencil.read_n40 (Pencil.coordinates c) a _ (quiet _ _ _ _),
    Pencil.reduce_n40 (Pencil.regular c)]

theorem load44 (c : Chart s u a) (x t : ℂ) :
    quad a (direction s u a (collisionPlane a x t)) (firstList (metric s u) 44) =
      Pencil.rn44 (gap s u) (ratio s u) a x 0 t := by
  rw [plane_direction]
  change quad a _ (condition s u 37) = _
  rw [Pencil.read_n44 (Pencil.coordinates c) a _ (quiet _ _ _ _),
    Pencil.reduce_n44 (Pencil.regular c)]

end
end Ericksen.AppendixJ.Transverse
