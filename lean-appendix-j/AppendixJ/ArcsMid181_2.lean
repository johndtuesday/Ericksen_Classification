import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree181

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem smallCube181 : smallCube Axial.source181 = true := by
  have h : quick onPlane 3 (tree181.sub (adjust (corrections 181))) Axial.source181 [(137438953473,.mul (.mul (.c 2) .h) Axial.source181.planeCoeff)] = true := by
    decide +kernel
  rw [share181] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
