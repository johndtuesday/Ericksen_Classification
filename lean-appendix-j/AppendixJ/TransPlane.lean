import AppendixJ.TransSlice0
import AppendixJ.TransSlice7
import AppendixJ.TransSlice18
import AppendixJ.TransSlice52
import AppendixJ.TransSlice79

namespace Ericksen.AppendixJ.Transverse
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

/-- The five remaining pivot quadratics vanish on the whole plane,
before taking the common zeros of the conic. -/
theorem five_zero (m p a x t : ℂ) :
    let y := collisionPlane a x t
    slice0 m p a y = 0 ∧ slice7 m p a y = 0 ∧ slice18 m p a y = 0 ∧
      slice52 m p a y = 0 ∧ slice79 m p a y = 0 := by
  simp [collisionPlane,slice0,slice7,slice18,slice52,slice79]

end
end Ericksen.AppendixJ.Transverse
