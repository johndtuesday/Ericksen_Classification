import AppendixJ.EndptPlane

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Original indices in the 214-row system, before the cuts. -/

def q1 : List Term :=
  [⟨3,14,Gap.polynomial [[4]]⟩,
   ⟨3,15,Gap.polynomial [[4]]⟩,
   ⟨6,11,Gap.polynomial [[-4]]⟩]

def q3 : List Term :=
  [⟨6,6,Gap.polynomial [[0,-4,4]]⟩,
   ⟨13,13,Gap.polynomial [[0,0,1,-1]]⟩,
   ⟨2,14,Gap.polynomial [[4,-4]]⟩,
   ⟨4,15,Gap.polynomial [[0,4]]⟩]

def q5 : List Term :=
  [⟨6,6,Gap.polynomial [[0,-4,4]]⟩,
   ⟨13,13,Gap.polynomial [[0,0,1,-1]]⟩,
   ⟨2,14,Gap.polynomial [[4,-4]]⟩,
   ⟨4,15,Gap.polynomial [[0,4]]⟩]

def q6 : List Term :=
  [⟨6,6,Gap.polynomial [[0,-4,4]]⟩,
   ⟨13,13,Gap.polynomial [[0,0,1,-1]]⟩,
   ⟨2,14,Gap.polynomial [[4,-4]]⟩,
   ⟨4,15,Gap.polynomial [[0,4]]⟩]

def q10 : List Term :=
  [⟨3,16,Gap.polynomial [[0,2]]⟩,
   ⟨3,6,Gap.polynomial [[-4]]⟩,
   ⟨3,14,Gap.polynomial [[8]]⟩,
   ⟨3,15,Gap.polynomial [[16]]⟩,
   ⟨6,11,Gap.polynomial [[-16]]⟩,
   ⟨11,14,Gap.polynomial [[4]]⟩,
   ⟨11,15,Gap.polynomial [[4]]⟩]

def q13 : List Term :=
  [⟨13,13,Gap.polynomial [[0,0,3,-3]]⟩,
   ⟨6,6,Gap.polynomial [[0,-20,20]]⟩,
   ⟨6,14,Gap.polynomial [[0,8,-8]]⟩,
   ⟨6,15,Gap.polynomial [[0,8,-8]]⟩,
   ⟨2,16,Gap.polynomial [[0,2,-2]]⟩,
   ⟨14,14,Gap.polynomial [[0,8,-8]]⟩,
   ⟨14,15,Gap.polynomial [[0,16,-16]]⟩,
   ⟨15,15,Gap.polynomial [[0,8,-8]]⟩,
   ⟨4,14,Gap.polynomial [[0,4]]⟩,
   ⟨4,15,Gap.polynomial [[0,20]]⟩]

def q17 : List Term :=
  [⟨13,13,Gap.polynomial [[0,3,-3]]⟩,
   ⟨6,6,Gap.polynomial [[-20,20]]⟩,
   ⟨6,14,Gap.polynomial [[8,-8]]⟩,
   ⟨6,15,Gap.polynomial [[8,-8]]⟩,
   ⟨2,16,Gap.polynomial [[2,-2]]⟩,
   ⟨14,14,Gap.polynomial [[8,-8]]⟩,
   ⟨14,15,Gap.polynomial [[16,-16]]⟩,
   ⟨15,15,Gap.polynomial [[8,-8]]⟩,
   ⟨4,14,Gap.polynomial [[4]]⟩,
   ⟨4,15,Gap.polynomial [[20]]⟩]

def q21 : List Term :=
  [⟨6,16,Gap.polynomial [[0,0,-2]]⟩,
   ⟨6,6,Gap.polynomial [[0,-4]]⟩,
   ⟨6,14,Gap.polynomial [[0,8]]⟩,
   ⟨2,16,Gap.polynomial [[0,2]]⟩,
   ⟨14,14,Gap.polynomial [[0,4]]⟩,
   ⟨14,15,Gap.polynomial [[0,8]]⟩,
   ⟨15,15,Gap.polynomial [[0,4]]⟩,
   ⟨2,14,Gap.polynomial [[-4]]⟩]

def q29 : List Term :=
  [⟨6,16,Gap.polynomial [[0,2,-2]]⟩,
   ⟨13,13,Gap.polynomial [[0,2,-2]]⟩,
   ⟨6,6,Gap.polynomial [[-12,12]]⟩,
   ⟨6,15,Gap.polynomial [[8,-8]]⟩,
   ⟨14,14,Gap.polynomial [[4,-4]]⟩,
   ⟨14,15,Gap.polynomial [[8,-8]]⟩,
   ⟨15,15,Gap.polynomial [[4,-4]]⟩,
   ⟨4,14,Gap.polynomial [[4]]⟩,
   ⟨4,15,Gap.polynomial [[16]]⟩]

def q32 : List Term :=
  [⟨3,13,Gap.polynomial [[-4]]⟩,
   ⟨11,13,Gap.polynomial [[-4]]⟩]

def q35 : List Term :=
  [⟨4,13,Gap.polynomial [[0,-4]]⟩,
   ⟨6,13,Gap.polynomial [[0,-8,8]]⟩,
   ⟨13,16,Gap.polynomial [[0,0,1,-1]]⟩,
   ⟨13,14,Gap.polynomial [[0,2,-2]]⟩,
   ⟨13,15,Gap.polynomial [[0,-4,4]]⟩]

def q39 : List Term :=
  [⟨4,13,Gap.polynomial [[-4]]⟩,
   ⟨6,13,Gap.polynomial [[-8,8]]⟩,
   ⟨13,16,Gap.polynomial [[0,1,-1]]⟩,
   ⟨13,14,Gap.polynomial [[2,-2]]⟩,
   ⟨13,15,Gap.polynomial [[-4,4]]⟩]

def q41 : List Term :=
  [⟨6,16,Gap.polynomial [[0,0,1]]⟩,
   ⟨6,14,Gap.polynomial [[0,16]]⟩,
   ⟨6,15,Gap.polynomial [[0,12]]⟩,
   ⟨2,16,Gap.polynomial [[0,5]]⟩,
   ⟨9,13,Gap.polynomial [[0,4]]⟩,
   ⟨14,14,Gap.polynomial [[0,12]]⟩,
   ⟨14,15,Gap.polynomial [[0,16]]⟩,
   ⟨15,15,Gap.polynomial [[0,4]]⟩,
   ⟨2,14,Gap.polynomial [[-16]]⟩]

def q43 : List Term :=
  [⟨6,16,Gap.polynomial [[0,-1,1]]⟩,
   ⟨13,13,Gap.polynomial [[0,2,-2]]⟩,
   ⟨6,6,Gap.polynomial [[-24,24]]⟩,
   ⟨6,15,Gap.polynomial [[4,-4]]⟩,
   ⟨2,16,Gap.polynomial [[-1,1]]⟩,
   ⟨9,13,Gap.polynomial [[-4,4]]⟩,
   ⟨14,14,Gap.polynomial [[4,-4]]⟩,
   ⟨14,15,Gap.polynomial [[16,-16]]⟩,
   ⟨15,15,Gap.polynomial [[12,-12]]⟩,
   ⟨4,14,Gap.polynomial [[8]]⟩,
   ⟨4,15,Gap.polynomial [[24]]⟩]

def q44 : List Term :=
  [⟨6,16,Gap.polynomial [[0,0,1,-1],[0,0,1,-1]]⟩,
   ⟨13,13,Gap.polynomial [[0,6,-12,6]]⟩,
   ⟨6,6,Gap.polynomial [[-60,116,-56],[0,-4,16]]⟩,
   ⟨3,3,Gap.polynomial [[-24,24]]⟩,
   ⟨3,11,Gap.polynomial [[-32,32]]⟩,
   ⟨6,14,Gap.polynomial [[-48,92,-44],[0,-4,28]]⟩,
   ⟨6,15,Gap.polynomial [[-48,88,-40],[0,-8,32]]⟩,
   ⟨2,16,Gap.polynomial [[0,-1,1],[0,-1,1]]⟩,
   ⟨9,13,Gap.polynomial [[0],[0,0,-8]]⟩,
   ⟨14,14,Gap.polynomial [[-8,20,-12],[0,4,4]]⟩,
   ⟨14,15,Gap.polynomial [[-16,32,-16],[0,0,16]]⟩,
   ⟨15,15,Gap.polynomial [[-8,12,-4],[0,-4,12]]⟩,
   ⟨4,16,Gap.polynomial [[0,-8,8]]⟩,
   ⟨2,6,Gap.polynomial [[0],[0,-24]]⟩,
   ⟨2,2,Gap.polynomial [[0],[12]]⟩,
   ⟨4,4,Gap.polynomial [[-20]]⟩,
   ⟨4,6,Gap.polynomial [[-72,72]]⟩,
   ⟨2,15,Gap.polynomial [[0],[0,-24]]⟩,
   ⟨4,14,Gap.polynomial [[-32,32]]⟩,
   ⟨4,15,Gap.polynomial [[-32,32]]⟩,
   ⟨11,11,Gap.polynomial [[-24,24]]⟩,
   ⟨2,14,Gap.polynomial [[0],[0,-24]]⟩,
   ⟨9,9,Gap.polynomial [[0],[0,16]]⟩]

def q47 : List Term :=
  [⟨6,16,Gap.polynomial [[0,0,-1,1]]⟩,
   ⟨6,6,Gap.polynomial [[0,-16,16]]⟩,
   ⟨6,14,Gap.polynomial [[0,-8,8]]⟩,
   ⟨6,15,Gap.polynomial [[0,-4,4]]⟩,
   ⟨13,13,Gap.polynomial [[0,0,2,-2]]⟩,
   ⟨2,16,Gap.polynomial [[0,-3,3]]⟩,
   ⟨9,13,Gap.polynomial [[0,-4,4]]⟩,
   ⟨14,14,Gap.polynomial [[0,-4,4]]⟩,
   ⟨15,15,Gap.polynomial [[0,4,-4]]⟩,
   ⟨2,14,Gap.polynomial [[12,-12]]⟩,
   ⟨4,14,Gap.polynomial [[0,4]]⟩,
   ⟨4,15,Gap.polynomial [[0,16]]⟩]

def q51 : List Term :=
  [⟨13,13,Gap.polynomial [[0,0,6,-8,2],[0,0,0,4]]⟩,
   ⟨6,6,Gap.polynomial [[0],[0,0,0,16]]⟩,
   ⟨6,16,Gap.polynomial [[0,0,6,-7,1],[0,0,0,5,-2]]⟩,
   ⟨9,13,Gap.polynomial [[0],[0,0,0,-4]]⟩,
   ⟨6,14,Gap.polynomial [[0,8,-12,4],[0,0,4,28]]⟩,
   ⟨6,15,Gap.polynomial [[0,16,-24,8],[0,0,8,28]]⟩,
   ⟨2,16,Gap.polynomial [[0,2,-3,1],[0,0,1,2]]⟩,
   ⟨2,6,Gap.polynomial [[0],[0,0,-24]]⟩,
   ⟨2,2,Gap.polynomial [[0],[0,12]]⟩,
   ⟨3,3,Gap.polynomial [[0,-8,8]]⟩,
   ⟨4,4,Gap.polynomial [[0,-4]]⟩,
   ⟨4,6,Gap.polynomial [[0,-8,8]]⟩,
   ⟨11,11,Gap.polynomial [[0,-8,8]]⟩,
   ⟨2,14,Gap.polynomial [[-4,4],[0,-4,-32]]⟩,
   ⟨2,15,Gap.polynomial [[0],[0,0,-24]]⟩,
   ⟨4,14,Gap.polynomial [[0,-8,8]]⟩,
   ⟨14,15,Gap.polynomial [[0,16,-24,8],[0,0,8,24]]⟩,
   ⟨15,15,Gap.polynomial [[0,12,-16,4],[0,0,8,16]]⟩,
   ⟨14,14,Gap.polynomial [[0,20,-24,4],[0,0,16,8]]⟩,
   ⟨9,9,Gap.polynomial [[0],[0,0,16]]⟩]

def q53 : List Term :=
  [⟨6,13,Gap.polynomial [[12]]⟩,
   ⟨13,14,Gap.polynomial [[-2]]⟩,
   ⟨13,15,Gap.polynomial [[-12]]⟩,
   ⟨13,16,Gap.polynomial [[0,-2]]⟩,
   ⟨9,16,Gap.polynomial [[-4]]⟩]

def q56 : List Term :=
  [⟨13,13,Gap.polynomial [[0,0,-4,6,0,-2],[0,0,0,-6,6]]⟩,
   ⟨6,6,Gap.polynomial [[0,-24,56,-40,8],[0,0,-16,16]]⟩,
   ⟨6,14,Gap.polynomial [[0,-16,36,-24,4],[0,0,-12,16,-4]]⟩,
   ⟨6,15,Gap.polynomial [[0,-56,116,-64,4],[0,0,-52,56,-4]]⟩,
   ⟨2,16,Gap.polynomial [[0,1,-3,3,-1],[0,0,0,-2,2]]⟩,
   ⟨6,16,Gap.polynomial [[0,0,-4,8,-4],[0,0,0,-4,4]]⟩,
   ⟨9,13,Gap.polynomial [[0,12,-24,12],[0,0,12,-12]]⟩,
   ⟨14,16,Gap.polynomial [[0,0,-8,16,-8],[0,0,0,-8,8]]⟩,
   ⟨15,16,Gap.polynomial [[0,0,-2,4,-2],[0,0,0,-2,2]]⟩,
   ⟨4,16,Gap.polynomial [[0,0,-5,8,-3],[0,0,0,-2]]⟩,
   ⟨2,14,Gap.polynomial [[-12,24,-12],[0,-12,20,-8]]⟩,
   ⟨3,3,Gap.polynomial [[0,-4,8,-4]]⟩,
   ⟨3,11,Gap.polynomial [[0,-8,16,-8]]⟩,
   ⟨4,4,Gap.polynomial [[0,-4,4]]⟩,
   ⟨4,6,Gap.polynomial [[0,-12,24,-12]]⟩,
   ⟨11,11,Gap.polynomial [[0,-4,8,-4]]⟩,
   ⟨4,14,Gap.polynomial [[0,-4,8,-4]]⟩,
   ⟨4,15,Gap.polynomial [[0,-4,8,-4]]⟩,
   ⟨14,14,Gap.polynomial [[0,20,-40,20],[0,0,20,-20]]⟩,
   ⟨14,15,Gap.polynomial [[0,-32,64,-32],[0,0,-32,32]]⟩,
   ⟨15,15,Gap.polynomial [[0,-60,120,-60],[0,0,-60,60]]⟩]

def q88 : List Term :=
  [⟨3,6,Gap.polynomial [[-36]]⟩,
   ⟨3,14,Gap.polynomial [[36]]⟩,
   ⟨3,15,Gap.polynomial [[84]]⟩,
   ⟨3,16,Gap.polynomial [[0,10]]⟩,
   ⟨11,16,Gap.polynomial [[0,4]]⟩,
   ⟨6,11,Gap.polynomial [[-84]]⟩,
   ⟨11,14,Gap.polynomial [[20]]⟩,
   ⟨11,15,Gap.polynomial [[36]]⟩]

def q89 : List Term :=
  [⟨6,16,Gap.polynomial [[0,2]]⟩,
   ⟨14,16,Gap.polynomial [[0,8]]⟩,
   ⟨15,16,Gap.polynomial [[0,8]]⟩,
   ⟨6,14,Gap.polynomial [[8]]⟩,
   ⟨6,6,Gap.polynomial [[-20]]⟩,
   ⟨14,14,Gap.polynomial [[-4]]⟩,
   ⟨14,15,Gap.polynomial [[16]]⟩,
   ⟨15,15,Gap.polynomial [[20]]⟩]

def q99 : List Term :=
  [⟨13,16,Gap.polynomial [[0,0,4,-4]]⟩,
   ⟨4,13,Gap.polynomial [[0,-20]]⟩,
   ⟨6,13,Gap.polynomial [[0,-48,48]]⟩,
   ⟨13,14,Gap.polynomial [[0,-8,8]]⟩,
   ⟨13,15,Gap.polynomial [[0,-28,28]]⟩]

def q109 : List Term :=
  [⟨6,16,Gap.polynomial [[0,8,-8]]⟩,
   ⟨13,13,Gap.polynomial [[0,12,-12]]⟩,
   ⟨14,16,Gap.polynomial [[0,12,-12]]⟩,
   ⟨15,16,Gap.polynomial [[0,12,-12]]⟩,
   ⟨4,14,Gap.polynomial [[32]]⟩,
   ⟨4,15,Gap.polynomial [[120]]⟩,
   ⟨6,6,Gap.polynomial [[-120,120]]⟩,
   ⟨6,14,Gap.polynomial [[40,-40]]⟩,
   ⟨6,15,Gap.polynomial [[88,-88]]⟩,
   ⟨2,16,Gap.polynomial [[4,-4]]⟩,
   ⟨4,16,Gap.polynomial [[0,2]]⟩,
   ⟨14,14,Gap.polynomial [[24,-24]]⟩,
   ⟨14,15,Gap.polynomial [[112,-112]]⟩,
   ⟨15,15,Gap.polynomial [[88,-88]]⟩]

def q111 : List Term :=
  [⟨13,16,Gap.polynomial [[0,4,-4]]⟩,
   ⟨4,13,Gap.polynomial [[-20]]⟩,
   ⟨6,13,Gap.polynomial [[-48,48]]⟩,
   ⟨13,14,Gap.polynomial [[-8,8]]⟩,
   ⟨13,15,Gap.polynomial [[-28,28]]⟩]

def q113 : List Term :=
  [⟨6,13,Gap.polynomial [[0,4,-4]]⟩,
   ⟨6,9,Gap.polynomial [[128,-128]]⟩,
   ⟨13,14,Gap.polynomial [[0,4,-4]]⟩,
   ⟨13,15,Gap.polynomial [[0,28,-28]]⟩,
   ⟨13,16,Gap.polynomial [[0,0,8,-8]]⟩,
   ⟨9,14,Gap.polynomial [[-16,16]]⟩,
   ⟨9,15,Gap.polynomial [[-96,96]]⟩,
   ⟨4,9,Gap.polynomial [[32]]⟩,
   ⟨9,16,Gap.polynomial [[0,-4,4]]⟩]

def q121 : List Term :=
  [⟨14,16,Gap.polynomial [[0,0,8]]⟩,
   ⟨15,16,Gap.polynomial [[0,0,8]]⟩,
   ⟨6,6,Gap.polynomial [[0,-24]]⟩,
   ⟨6,14,Gap.polynomial [[0,16]]⟩,
   ⟨2,16,Gap.polynomial [[0,2]]⟩,
   ⟨14,15,Gap.polynomial [[0,24]]⟩,
   ⟨15,15,Gap.polynomial [[0,24]]⟩,
   ⟨2,14,Gap.polynomial [[-4]]⟩]

def q123 : List Term :=
  [⟨6,13,Gap.polynomial [[-8]]⟩,
   ⟨13,16,Gap.polynomial [[0,-3]]⟩,
   ⟨13,14,Gap.polynomial [[2]]⟩,
   ⟨13,15,Gap.polynomial [[-8]]⟩]

def q131 : List Term :=
  [⟨2,16,Gap.polynomial [[0,-2,2]]⟩,
   ⟨4,16,Gap.polynomial [[0,0,2]]⟩,
   ⟨4,14,Gap.polynomial [[0,-4]]⟩,
   ⟨2,14,Gap.polynomial [[4,-4]]⟩]

def q143 : List Term :=
  [⟨2,16,Gap.polynomial [[0,-2,2]]⟩,
   ⟨4,16,Gap.polynomial [[0,0,2]]⟩,
   ⟨4,14,Gap.polynomial [[0,-4]]⟩,
   ⟨2,14,Gap.polynomial [[4,-4]]⟩]

def q145 : List Term :=
  [⟨6,16,Gap.polynomial [[0,8,-8]]⟩,
   ⟨13,13,Gap.polynomial [[0,8,-8]]⟩,
   ⟨14,16,Gap.polynomial [[0,4,-4]]⟩,
   ⟨15,16,Gap.polynomial [[0,4,-4]]⟩,
   ⟨6,14,Gap.polynomial [[16,-16]]⟩,
   ⟨4,14,Gap.polynomial [[28]]⟩,
   ⟨4,15,Gap.polynomial [[96]]⟩,
   ⟨6,6,Gap.polynomial [[-72,72]]⟩,
   ⟨6,15,Gap.polynomial [[80,-80]]⟩,
   ⟨4,16,Gap.polynomial [[0,2]]⟩,
   ⟨14,14,Gap.polynomial [[16,-16]]⟩,
   ⟨14,15,Gap.polynomial [[72,-72]]⟩,
   ⟨15,15,Gap.polynomial [[56,-56]]⟩]

def q156 : List Term :=
  [⟨3,16,Gap.polynomial [[-4]]⟩,
   ⟨11,16,Gap.polynomial [[-4]]⟩]

def q165 : List Term :=
  [⟨2,16,Gap.polynomial [[0],[0,0,-2,2]]⟩,
   ⟨4,16,Gap.polynomial [[0,-4,4],[0,0,-4,2]]⟩,
   ⟨6,16,Gap.polynomial [[0,-8,16,-8],[0,0,-8,8]]⟩,
   ⟨14,16,Gap.polynomial [[0,4,-8,4],[0,0,4,-4]]⟩,
   ⟨15,16,Gap.polynomial [[0,-4,8,-4],[0,0,-4,4]]⟩,
   ⟨2,14,Gap.polynomial [[0],[0,4,-4]]⟩,
   ⟨4,14,Gap.polynomial [[0],[0,0,-4]]⟩]

def q177 : List Term :=
  [⟨2,16,Gap.polynomial [[0],[0,-2,2]]⟩,
   ⟨4,16,Gap.polynomial [[-4,4],[0,-4,2]]⟩,
   ⟨6,16,Gap.polynomial [[-8,16,-8],[0,-8,8]]⟩,
   ⟨14,16,Gap.polynomial [[4,-8,4],[0,4,-4]]⟩,
   ⟨15,16,Gap.polynomial [[-4,8,-4],[0,-4,4]]⟩,
   ⟨2,14,Gap.polynomial [[0],[4,-4]]⟩,
   ⟨4,14,Gap.polynomial [[0],[0,-4]]⟩]

def q178 : List Term :=
  [⟨6,16,Gap.polynomial [[0,5,-12,7],[0,0,-2,16]]⟩,
   ⟨14,16,Gap.polynomial [[0,6,-12,6],[0,0,0,12]]⟩,
   ⟨15,16,Gap.polynomial [[0,4,-10,6],[0,0,-2,16]]⟩,
   ⟨6,6,Gap.polynomial [[20,-52,32],[0,-12]]⟩,
   ⟨6,14,Gap.polynomial [[12,-32,20],[0,-8,-64]]⟩,
   ⟨6,15,Gap.polynomial [[28,-80,52],[0,-24]]⟩,
   ⟨3,3,Gap.polynomial [[4,-4]]⟩,
   ⟨3,11,Gap.polynomial [[-8,8]]⟩,
   ⟨4,6,Gap.polynomial [[12,-12]]⟩,
   ⟨4,14,Gap.polynomial [[4,-4]]⟩,
   ⟨4,15,Gap.polynomial [[12,-12]]⟩,
   ⟨11,11,Gap.polynomial [[4,-4]]⟩,
   ⟨2,16,Gap.polynomial [[0],[0,0,-14]]⟩,
   ⟨9,13,Gap.polynomial [[0],[0,0,-4]]⟩,
   ⟨14,14,Gap.polynomial [[-8,12,-4],[0,-4,-48]]⟩,
   ⟨14,15,Gap.polynomial [[8,-24,16],[0,-8,-56]]⟩,
   ⟨15,15,Gap.polynomial [[8,-28,20],[0,-12,8]]⟩,
   ⟨4,16,Gap.polynomial [[0,1,-1]]⟩,
   ⟨2,6,Gap.polynomial [[0],[0,24]]⟩,
   ⟨2,15,Gap.polynomial [[0],[0,24]]⟩,
   ⟨2,2,Gap.polynomial [[0],[-12]]⟩,
   ⟨9,9,Gap.polynomial [[0],[0,80]]⟩,
   ⟨2,14,Gap.polynomial [[0],[0,72]]⟩]

def q179 : List Term :=
  [⟨3,6,Gap.polynomial [[-26,26]]⟩,
   ⟨3,14,Gap.polynomial [[-30,30]]⟩,
   ⟨11,14,Gap.polynomial [[-10,10]]⟩,
   ⟨3,16,Gap.polynomial [[0,-5,5]]⟩,
   ⟨11,16,Gap.polynomial [[0,-8,8]]⟩,
   ⟨6,11,Gap.polynomial [[-14,14]]⟩,
   ⟨3,15,Gap.polynomial [[-66,66]]⟩,
   ⟨11,15,Gap.polynomial [[-54,54]]⟩]

def q181 : List Term :=
  [⟨6,16,Gap.polynomial [[0,0,22]]⟩,
   ⟨14,16,Gap.polynomial [[0,0,22]]⟩,
   ⟨15,16,Gap.polynomial [[0,0,18]]⟩,
   ⟨6,14,Gap.polynomial [[0,28]]⟩,
   ⟨6,15,Gap.polynomial [[0,72]]⟩,
   ⟨2,16,Gap.polynomial [[0,2]]⟩,
   ⟨9,13,Gap.polynomial [[0,24]]⟩,
   ⟨14,14,Gap.polynomial [[0,-16]]⟩,
   ⟨14,15,Gap.polynomial [[0,24]]⟩,
   ⟨15,15,Gap.polynomial [[0,24]]⟩,
   ⟨2,14,Gap.polynomial [[-16]]⟩]

def q190 : List Term :=
  [⟨6,16,Gap.polynomial [[0,-45,92,-47],[0,0,2,-4]]⟩,
   ⟨13,13,Gap.polynomial [[0,24,-48,24]]⟩,
   ⟨14,16,Gap.polynomial [[0,-30,62,-32],[0,0,2,-6]]⟩,
   ⟨15,16,Gap.polynomial [[0,-28,56,-28],[0,0,0,-6]]⟩,
   ⟨6,6,Gap.polynomial [[-524,1036,-512],[0,-12,48]]⟩,
   ⟨6,14,Gap.polynomial [[-412,812,-400],[0,-12,84]]⟩,
   ⟨6,15,Gap.polynomial [[-524,1024,-500],[0,-24,96]]⟩,
   ⟨3,3,Gap.polynomial [[-132,132]]⟩,
   ⟨3,11,Gap.polynomial [[-216,216]]⟩,
   ⟨11,11,Gap.polynomial [[-132,132]]⟩,
   ⟨2,16,Gap.polynomial [[0,-2,2],[0,-2,4]]⟩,
   ⟨9,13,Gap.polynomial [[0],[0,0,-44]]⟩,
   ⟨14,14,Gap.polynomial [[-72,148,-76],[0,4,16]]⟩,
   ⟨14,15,Gap.polynomial [[-200,400,-200],[0,0,32]]⟩,
   ⟨15,15,Gap.polynomial [[-120,228,-108],[0,-12,16]]⟩,
   ⟨4,6,Gap.polynomial [[-524,524]]⟩,
   ⟨4,14,Gap.polynomial [[-212,212]]⟩,
   ⟨4,15,Gap.polynomial [[-284,284]]⟩,
   ⟨4,16,Gap.polynomial [[0,-49,49]]⟩,
   ⟨2,6,Gap.polynomial [[0],[0,-72]]⟩,
   ⟨2,15,Gap.polynomial [[0],[0,-72]]⟩,
   ⟨2,2,Gap.polynomial [[0],[36]]⟩,
   ⟨4,4,Gap.polynomial [[-120]]⟩,
   ⟨2,14,Gap.polynomial [[0],[0,-72]]⟩,
   ⟨9,9,Gap.polynomial [[0],[0,48]]⟩]

def q192 : List Term :=
  [⟨13,16,Gap.polynomial [[0,-10,29,-28,9],[0,0,-1,4,-3]]⟩,
   ⟨6,13,Gap.polynomial [[0],[0,0,4,-4]]⟩,
   ⟨13,14,Gap.polynomial [[0,3,-6,3],[0,3,-6,3]]⟩,
   ⟨13,15,Gap.polynomial [[0],[0,0,8,-8]]⟩,
   ⟨9,16,Gap.polynomial [[0],[0,0,6,-6]]⟩,
   ⟨9,14,Gap.polynomial [[0],[0,28,-28]]⟩,
   ⟨6,9,Gap.polynomial [[0],[0,128,-128]]⟩,
   ⟨9,15,Gap.polynomial [[0],[0,32,-32]]⟩,
   ⟨4,9,Gap.polynomial [[0],[0,32]]⟩]

def q199 : List Term :=
  [⟨6,16,Gap.polynomial [[0,0,-7,7]]⟩,
   ⟨14,16,Gap.polynomial [[0,0,-5,5]]⟩,
   ⟨15,16,Gap.polynomial [[0,0,-3,3]]⟩,
   ⟨13,13,Gap.polynomial [[0,0,4,-4]]⟩,
   ⟨4,14,Gap.polynomial [[0,14]]⟩,
   ⟨4,15,Gap.polynomial [[0,48]]⟩,
   ⟨6,6,Gap.polynomial [[0,-48,48]]⟩,
   ⟨6,14,Gap.polynomial [[0,2,-2]]⟩,
   ⟨6,15,Gap.polynomial [[0,4,-4]]⟩,
   ⟨4,16,Gap.polynomial [[0,0,1]]⟩,
   ⟨9,13,Gap.polynomial [[0,-12,12]]⟩,
   ⟨14,14,Gap.polynomial [[0,16,-16]]⟩,
   ⟨14,15,Gap.polynomial [[0,36,-36]]⟩,
   ⟨15,15,Gap.polynomial [[0,28,-28]]⟩,
   ⟨2,14,Gap.polynomial [[6,-6]]⟩]

def q212 : List Term :=
  [⟨3,6,Gap.polynomial [[18,-18]]⟩,
   ⟨3,16,Gap.polynomial [[0,5,-5]]⟩,
   ⟨11,16,Gap.polynomial [[0,4,-4]]⟩,
   ⟨6,11,Gap.polynomial [[6,-6]]⟩,
   ⟨3,15,Gap.polynomial [[58,-58]]⟩,
   ⟨11,15,Gap.polynomial [[46,-46]]⟩,
   ⟨3,14,Gap.polynomial [[22,-22]]⟩,
   ⟨11,14,Gap.polynomial [[18,-18]]⟩]

def index : Fin 40 → Fin 214 :=
  ![1,3,5,6,10,13,17,21,29,32,35,39,41,43,44,47,51,53,56,88,89,99,109,111,113,121,123,131,143,145,156,165,177,178,179,181,190,192,199,212]

def numerator (i : Fin 40) : List Term :=
  match i.val with
  | 0 => q1
  | 1 => q3
  | 2 => q5
  | 3 => q6
  | 4 => q10
  | 5 => q13
  | 6 => q17
  | 7 => q21
  | 8 => q29
  | 9 => q32
  | 10 => q35
  | 11 => q39
  | 12 => q41
  | 13 => q43
  | 14 => q44
  | 15 => q47
  | 16 => q51
  | 17 => q53
  | 18 => q56
  | 19 => q88
  | 20 => q89
  | 21 => q99
  | 22 => q109
  | 23 => q111
  | 24 => q113
  | 25 => q121
  | 26 => q123
  | 27 => q131
  | 28 => q143
  | 29 => q145
  | 30 => q156
  | 31 => q165
  | 32 => q177
  | 33 => q178
  | 34 => q179
  | 35 => q181
  | 36 => q190
  | 37 => q192
  | 38 => q199
  | _ => q212

def denominator (i : Fin 40) : Form :=
  match i.val with
  | 0 => Gap.polynomial [[1]]
  | 1 => Gap.polynomial [[-1,1]]
  | 2 => Gap.polynomial [[0,1]]
  | 3 => Gap.polynomial [[0,-1,1]]
  | 4 => Gap.polynomial [[1]]
  | 5 => Gap.polynomial [[-1,1]]
  | 6 => Gap.polynomial [[-1,1]]
  | 7 => Gap.polynomial [[0,1]]
  | 8 => Gap.polynomial [[-1,1]]
  | 9 => Gap.polynomial [[1]]
  | 10 => Gap.polynomial [[-1,1]]
  | 11 => Gap.polynomial [[-1,1]]
  | 12 => Gap.polynomial [[0,1]]
  | 13 => Gap.polynomial [[2]]
  | 14 => Gap.polynomial [[-2,2]]
  | 15 => Gap.polynomial [[0,-2,2]]
  | 16 => Gap.polynomial [[0,2,-2],[0,0,2]]
  | 17 => Gap.polynomial [[1]]
  | 18 => Gap.polynomial [[0,-2,4,-2],[0,0,-2,2]]
  | 19 => Gap.polynomial [[1]]
  | 20 => Gap.polynomial [[1]]
  | 21 => Gap.polynomial [[-1,1]]
  | 22 => Gap.polynomial [[-1,1]]
  | 23 => Gap.polynomial [[-1,1]]
  | 24 => Gap.polynomial [[1,-2,1]]
  | 25 => Gap.polynomial [[0,1]]
  | 26 => Gap.polynomial [[1]]
  | 27 => Gap.polynomial [[1,-1],[0,1]]
  | 28 => Gap.polynomial [[0,1,-1],[0,0,1]]
  | 29 => Gap.polynomial [[-1,1]]
  | 30 => Gap.polynomial [[1]]
  | 31 => Gap.polynomial [[-1,2,-1],[0,-1,1]]
  | 32 => Gap.polynomial [[-1,2,-1],[0,-1,1]]
  | 33 => Gap.polynomial [[0],[0,2]]
  | 34 => Gap.polynomial [[0],[0,1]]
  | 35 => Gap.polynomial [[0,1]]
  | 36 => Gap.polynomial [[-2,2]]
  | 37 => Gap.polynomial [[1,-2,1]]
  | 38 => Gap.polynomial [[0,-1,1]]
  | _ => Gap.polynomial [[1,-1],[0,1]]

end
end Ericksen.AppendixJ.Ends
