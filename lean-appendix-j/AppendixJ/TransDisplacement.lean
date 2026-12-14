import AppendixJ.TransBend
import AppendixJ.TransPlane
import AppendixJ.TransLoads
import AppendixJ.TransSample
import AppendixJ.TransRestrict0
import AppendixJ.TransRestrict7
import AppendixJ.TransRestrict18
import AppendixJ.TransRestrict52
import AppendixJ.TransRestrict79

namespace Ericksen.AppendixJ.Transverse
open Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 16000

variable {s u : ℝ} {a : ℂ}

def forcingPair (s u a x t : ℂ) :=
  pairOfRows s u a (Pencil.rn40 (gap s u) (ratio s u) a x 0 t)
    (Pencil.rn44 (gap s u) (ratio s u) a x 0 t)

/-- The actual second displacement in the binary test, including the
sign and the row scalings. Only coordinates 5 and 8 can be nonzero. -/
theorem on_plane (c : Chart s u a) (x t : ℂ) :
    Polar.second c (collisionPlane a x t) = insertSolved ℂ (forcingPair s u a x t) := by
  have d := Pencil.coordinates c
  obtain ⟨h0,h7,h18,h52,h79⟩ := five_zero (gap s u) (ratio s u) a x t
  unfold forcingPair
  rw [← two_columns c,map_add,map_smul,map_smul]
  funext i
  simp [Polar.second,Fin.sum_univ_succ,selected,weights,raw,
    show ascending s u = metric s u from rfl,translation,
    restrict0 d c.nz c.minus,restrict7 d c.nz c.minus,restrict18 d c.nz c.minus,
    restrict52 d c.nz c.minus,restrict79 d c.nz c.minus,load40 c,load44 c,h0,h7,h18,h52,h79]
  ring

theorem graph_bend (c : Chart s u a) (x t : ℂ) :
    Polar.bend (graph c) (collisionPlane a x t) = insertSolved ℂ (forcingPair s u a x t) :=
  (Polar.bend_graph c _).trans (on_plane c x t)

/-- This expression contains only directional coefficients of polynomials
and the explicit two-coordinate solution of the linear system. -/
def correctedCube (s u : ℝ) (a x t : ℂ) (i : Fin 6) : ℂ :=
  let z := Pencil.reduced a x 0 t
  let p := Polar.six s u a i
  Polar.sample 3 z p + Polar.cross p z (insertSolved ℂ (forcingPair s u a x t))

theorem computed_cube (c : Chart s u a) (x t : ℂ) :
    (Polar.readings c).cube x t = correctedCube s u a x t := by
  funext i
  simp only [Polar.readings,correctedCube,plane_direction,Pencil.plane_eq (Pencil.regular c),
    on_plane c]

end
end Ericksen.AppendixJ.Transverse
