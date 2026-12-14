import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree56

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem smallCube56 : smallCube Axial.source56 = true := by
  have h : quick onPlane 3 tree56 Axial.source56 [(137438953473,.mul (.mul (.c 2) .h) Axial.source56.planeCoeff)] = true := by
    decide +kernel
  rw [share56] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
