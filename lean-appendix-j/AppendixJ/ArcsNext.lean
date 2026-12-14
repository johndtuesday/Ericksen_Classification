import AppendixJ.ArcsRows
import AppendixJ.ArcsPlane
import AppendixJ.ArcsMid097_0
import AppendixJ.ArcsMid097_1
import AppendixJ.ArcsMid097_2
import AppendixJ.ArcsMid097_3
import AppendixJ.ArcsMid097_4
import AppendixJ.ArcsProofS097_5
import AppendixJ.ArcsMid130_0
import AppendixJ.ArcsMid130_1
import AppendixJ.ArcsMid130_2
import AppendixJ.ArcsMid130_3
import AppendixJ.ArcsMid130_4
import AppendixJ.ArcsProofS130_5
import AppendixJ.ArcsMid181_0
import AppendixJ.ArcsMid181_1
import AppendixJ.ArcsMid181_2
import AppendixJ.ArcsMid181_3
import AppendixJ.ArcsMid181_4
import AppendixJ.ArcsRecover181
import AppendixJ.ArcsMid182_0
import AppendixJ.ArcsMid182_1
import AppendixJ.ArcsMid182_2
import AppendixJ.ArcsMid182_3
import AppendixJ.ArcsMid182_4
import AppendixJ.ArcsRecover182

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (PivotGraph source extend Entry)
variable (b : Place s u a) (H : PivotGraph s u a)
include b

theorem entry97 : Entry (extend H) 10 :=
  checked_entry b pivots_checked H 10
    ⟨flat97,second97,smallCube97,cubed97,left97,right97⟩

theorem entry130 : Entry (extend H) 12 :=
  checked_entry b pivots_checked H 12
    ⟨flat130,second130,smallCube130,cubed130,left130,right130⟩

theorem entry181 : Entry (extend H) 15 :=
  from_panels b pivots_checked H 15
    ⟨flat181,second181,smallCube181,left181,right181⟩ panels181

theorem entry182 : Entry (extend H) 16 :=
  from_panels b pivots_checked H 16
    ⟨flat182,second182,smallCube182,left182,right182⟩ panels182

end
end Ericksen.AppendixJ.ArcJet
