import AppendixJ.ArcsVerify

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

theorem noLinear44 : noLinear Axial.source44 = true := by
  simp only [noLinear,← Fast.run_eq]
  decide +kernel

theorem onTwo44 : onTwo Axial.source44 = true := by
  simp only [onTwo,quadratic,← Fast.run_eq]
  decide +kernel

theorem onThree44 : onThree Axial.source44 = true := by
  simp only [onThree,restricted,← Fast.run_eq]
  decide +kernel

theorem left44 : left Axial.source44 = true := by decide +kernel

theorem right44 : right Axial.source44 = true := by decide +kernel


end
end Ericksen.AppendixJ.ArcJet
