import AppendixJ.ArcsVerify

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem noLinear41 : noLinear Axial.source41 = true := by
  simp only [noLinear,← Fast.run_eq]
  decide +kernel

theorem onTwo41 : onTwo Axial.source41 = true := by
  simp only [onTwo,quadratic,← Fast.run_eq]
  decide +kernel

theorem onThree41 : onThree Axial.source41 = true := by
  simp only [onThree,restricted,← Fast.run_eq]
  decide +kernel

theorem left41 : left Axial.source41 = true := by decide +kernel

theorem right41 : right Axial.source41 = true := by decide +kernel


end
end Ericksen.AppendixJ.ArcJet
