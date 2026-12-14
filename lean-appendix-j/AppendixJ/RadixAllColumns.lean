import AppendixJ.RadixOrdinary0
import AppendixJ.RadixOrdinary1
import AppendixJ.RadixOrdinary2
import AppendixJ.RadixOrdinary3
import AppendixJ.RadixOrdinary4
import AppendixJ.RadixOrdinary5
import AppendixJ.RadixOrdinary6
import AppendixJ.RadixOrdinary7
import AppendixJ.RadixOrdinary8
import AppendixJ.RadixOrdinary9
import AppendixJ.RadixOrdinary10
import AppendixJ.RadixOrdinary11
import AppendixJ.RadixOrdinary12
import AppendixJ.RadixOrdinary13
import AppendixJ.RadixSpecial0
import AppendixJ.RadixSpecial1
import AppendixJ.RadixSpecial2
import AppendixJ.RadixSpecial3
import AppendixJ.RadixSpecial4
import AppendixJ.RadixSpecial5
import AppendixJ.RadixSpecial6
import AppendixJ.RadixSpecial7
import AppendixJ.RadixSpecial8
import AppendixJ.RadixSpecial9
import AppendixJ.RadixSpecial10
import AppendixJ.RadixSpecial11
import AppendixJ.RadixSpecial12
import AppendixJ.RadixSpecial13

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem ordinary_all (i j : Fin 14) : ordinaryCheck i j = true := by
  fin_cases j
  · exact ordinaryCheck0 i
  · exact ordinaryCheck1 i
  · exact ordinaryCheck2 i
  · exact ordinaryCheck3 i
  · exact ordinaryCheck4 i
  · exact ordinaryCheck5 i
  · exact ordinaryCheck6 i
  · exact ordinaryCheck7 i
  · exact ordinaryCheck8 i
  · exact ordinaryCheck9 i
  · exact ordinaryCheck10 i
  · exact ordinaryCheck11 i
  · exact ordinaryCheck12 i
  · exact ordinaryCheck13 i

theorem special_all (i j : Fin 14) : specialCheck i j = true := by
  fin_cases j
  · exact specialCheck0 i
  · exact specialCheck1 i
  · exact specialCheck2 i
  · exact specialCheck3 i
  · exact specialCheck4 i
  · exact specialCheck5 i
  · exact specialCheck6 i
  · exact specialCheck7 i
  · exact specialCheck8 i
  · exact specialCheck9 i
  · exact specialCheck10 i
  · exact specialCheck11 i
  · exact specialCheck12 i
  · exact specialCheck13 i

end
end Ericksen.AppendixJ.Radix
