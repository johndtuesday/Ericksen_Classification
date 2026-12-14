import AppendixJ.EndptCover

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Radix
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000

/-! Coordinate 13 in the original numbering. -/
def second4Den : Form := Gap.polynomial [[0,0,-1,1]]

def second4Factors : List Factor :=
  [⟨3,0,Gap.polynomial [[-1]]⟩]

theorem second4Check : checkPower .second 4 2 second4Den second4Factors = true := by
  decide +kernel

theorem second4Unit : zeroTest (.sub (.mul second4Den (Gap.polynomial [[0],[0,186480,-1077084,2120200,-516079,-4396510,7058944,-3012516,-3332571,5454854,-3481970,1196476,-216160,15936],[0,0,396270,-1958211,3022126,517284,-6793646,7333305,-930666,-4172946,3879236,-1582224,313280,-23808],[0,0,0,209790,-857817,934713,738480,-2372173,1585181,291080,-912730,480788,-105184,7872]]))
    (.mul (.c 1) (gate .second))) = true := by
  decide +kernel

theorem second4Power {h u : ℝ} (nz : (gate .second).read h u ≠ 0) :
    X (4 : Fin 8) ^ 2 ∈ stage .second h u 4 :=
  member _ _ _ _ (by decide) second4Check (denominator_ne _ _ _ nz (by decide) second4Unit)

end
end Ericksen.AppendixJ.Ends
