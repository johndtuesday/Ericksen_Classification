import AppendixJ.ArcsComplete

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-- Separate the seven free coordinates into four groups.
Each term of total degree three misses at least one group. -/
def layout : Grouping := ![0,1,2,1,0,3,2]

end
end Ericksen.AppendixJ.ArcJet
