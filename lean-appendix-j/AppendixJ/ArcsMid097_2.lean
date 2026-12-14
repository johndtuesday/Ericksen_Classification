import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree97

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem smallCube97 : smallCube Axial.source97 = true := by
  have h : quick onPlane 3 (tree97.sub (adjust (corrections 97))) Axial.source97 [(137438953473,.mul (.mul (.c 2) .h) Axial.source97.planeCoeff)] = true := by
    decide +kernel
  rw [share97] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
