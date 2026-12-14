import AppendixJ.ArcsRows
import AppendixJ.ArcsRapid
import AppendixJ.ArcsMid056_0
import AppendixJ.ArcsMid057_0
import AppendixJ.ArcsMid097_0
import AppendixJ.ArcsMid130_0
import AppendixJ.ArcsMid178_0
import AppendixJ.ArcsMid181_0
import AppendixJ.ArcsMid182_0
import AppendixJ.ArcsMid592_0
import AppendixJ.ArcsMid677_0
import AppendixJ.ArcsMid681_0

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (source pivots ambientRow)

/-- All comparisons use the original ambient row modulo the same ideal.
This statement does not require the full cubic or either axis identity. -/
theorem order_all (b : Place s u a) (i : Fin 21) :
    difference a (source i).index ∈ vars 17 ^ 2 ∧
    ambientRow s u a (source i).index - difference a (source i).index ∈ pivots s u a := by
  refine ⟨?_,differs b _⟩
  fin_cases i
  · exact order_two b Axial.source3 noLinear3
  · exact order_two b Axial.source13 noLinear13
  · exact order_two b Axial.source24 noLinear24
  · exact order_two b Axial.source32 noLinear32
  · exact order_two b Axial.source41 noLinear41
  · exact order_two b Axial.source44 noLinear44
  · exact order_two b Axial.source53 noLinear53
  · exact vanishes_twice b Axial.source56 flat56
  · exact vanishes_twice b Axial.source57 flat57
  · exact order_two b Axial.source80 noLinear80
  · exact vanishes_twice b Axial.source97 flat97
  · exact order_two b Axial.source113 noLinear113
  · exact vanishes_twice b Axial.source130 flat130
  · exact order_two b Axial.source156 noLinear156
  · exact vanishes_twice b Axial.source178 flat178
  · exact vanishes_twice b Axial.source181 flat181
  · exact vanishes_twice b Axial.source182 flat182
  · exact order_two b Axial.source298 noLinear298
  · exact vanishes_twice b Axial.source592 flat592
  · exact vanishes_twice b Axial.source677 flat677
  · exact vanishes_twice b Axial.source681 flat681

end
end Ericksen.AppendixJ.ArcJet
