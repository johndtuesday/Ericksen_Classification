import AppendixJ.EndptFirst0
import AppendixJ.EndptFirst1
import AppendixJ.EndptFirst2
import AppendixJ.EndptFirst3
import AppendixJ.EndptFirst4
import AppendixJ.EndptFirst5
import AppendixJ.EndptFirst6
import AppendixJ.EndptFirst7
import AppendixJ.EndptSecond0
import AppendixJ.EndptSecond1
import AppendixJ.EndptSecond2
import AppendixJ.EndptSecond3
import AppendixJ.EndptSecond4
import AppendixJ.EndptSecond5
import AppendixJ.EndptSecond6
import AppendixJ.EndptSecond7
import AppendixJ.EndptThird0
import AppendixJ.EndptThird1
import AppendixJ.EndptThird2
import AppendixJ.EndptThird3
import AppendixJ.EndptThird4
import AppendixJ.EndptThird5
import AppendixJ.EndptThird6
import AppendixJ.EndptThird7
import AppendixJ.EndptGap0
import AppendixJ.EndptGap1
import AppendixJ.EndptGap2
import AppendixJ.EndptGap3
import AppendixJ.EndptGap4
import AppendixJ.EndptGap5
import AppendixJ.EndptGap6
import AppendixJ.EndptGap7

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-- All successive ideal memberships, in the order of the actual sections. -/
theorem powers (c : Cut) {h u : ℝ} (nz : (gate c).read h u ≠ 0) :
    PowerWitness (rows c h u) (layout c).readings (layout c).powers := by
  intro j
  cases c <;> fin_cases j
  · exact first0Power nz
  · exact first1Power nz
  · exact first2Power nz
  · exact first3Power nz
  · exact first4Power nz
  · exact first5Power nz
  · exact first6Power nz
  · exact first7Power nz
  · exact second0Power nz
  · exact second1Power nz
  · exact second2Power nz
  · exact second3Power nz
  · exact second4Power nz
  · exact second5Power nz
  · exact second6Power nz
  · exact second7Power nz
  · exact third0Power nz
  · exact third1Power nz
  · exact third2Power nz
  · exact third3Power nz
  · exact third4Power nz
  · exact third5Power nz
  · exact third6Power nz
  · exact third7Power nz
  · exact gap0Power nz
  · exact gap1Power nz
  · exact gap2Power nz
  · exact gap3Power nz
  · exact gap4Power nz
  · exact gap5Power nz
  · exact gap6Power nz
  · exact gap7Power nz

end
end Ericksen.AppendixJ.Ends
