import AppendixJ.ArcsVerify

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem noLinear24 : noLinear Axial.source24 = true := by
  simp only [noLinear,← Fast.run_eq]
  decide +kernel

theorem onTwo24 : onTwo Axial.source24 = true := by
  simp only [onTwo,quadratic,← Fast.run_eq]
  decide +kernel

theorem onThree24 : onThree Axial.source24 = true := by
  simp only [onThree,restricted,← Fast.run_eq]
  decide +kernel

theorem left24 : left Axial.source24 = true := by decide +kernel

theorem right24 : right Axial.source24 = true := by decide +kernel


end
end Ericksen.AppendixJ.ArcJet
