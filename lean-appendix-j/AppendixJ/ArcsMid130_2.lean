import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree130

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem smallCube130 : smallCube Axial.source130 = true := by
  have h : quick onPlane 3 (tree130.sub (adjust (corrections 130))) Axial.source130 [(137438953473,.mul (.mul (.c 2) .h) Axial.source130.planeCoeff)] = true := by
    decide +kernel
  rw [share130] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
