import AppendixJ.ArcsRapid
import AppendixJ.ArcsTree681

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem smallCube681 : smallCube Axial.source681 = true := by
  have h : quick onPlane 3 (tree681.sub (adjust (corrections 681))) Axial.source681 [(137438953473,.mul (.mul (.c 2) .h) Axial.source681.planeCoeff)] = true := by
    decide +kernel
  rw [share681] at h
  exact quick_ok h

end
end Ericksen.AppendixJ.ArcJet
