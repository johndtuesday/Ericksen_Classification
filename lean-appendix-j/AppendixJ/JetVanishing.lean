import AppendixJ.JetRows

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1300000
variable {d : Fin 3 → ℂ} {b : Fin 9 → ℂ} (still : labelJet d b 0 = 0)

theorem restore_zero (r : ℂ) : restore (M := ℂ) r 0 0 = 0 := by
  funext i k
  fin_cases i <;> fin_cases k <;> simp [restore]

theorem residual_zero (r : ℂ) : residual (M := ℂ) r 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [residual]

include still

theorem force_zero : forceAt d b 0 = 0 := by
  funext i
  simp [forceAt,still,diff,transport]

theorem second_zero : second d b 0 0 = 0 := by
  rw [second,force_zero still,restore_zero]

theorem tests_zero : tests d b 0 0 = 0 := by
  have cu : curlRows (labelRatio d) (0 : Fin 3 → Fin 6 → ℂ) = 0 := by
    have h (i) : labelSymbol (labelRatio d) i (0 : Fin 6 → ℂ) = 0 := by
      fin_cases i <;> simp [labelSymbol]
    funext i
    simp [curlRows,symbolCurl,h]
  have tt : top d b 0 0 = 0 := by
    funext i j
    have z : Fin.append (0 : Fin 9 → ℂ) (0 : Fin 6 → ℂ) = 0 := by
      funext i
      induction i using @Fin.addCases 9 6 <;> simp
    simp [top,still,z,diff]
  have tr : transport b (0 : Fin 3 → Fin 6 → ℂ) = 0 := by funext i j; simp [transport]
  funext i
  induction i using @Fin.addCases 11 45
  · simp only [tests,Fin.append_left,lower,force_zero still,restore_zero,cu,Pi.zero_apply,sub_self]
  · simp only [tests,Fin.append_right,second_zero still,tt,tr,residual_zero,Pi.zero_apply]

theorem eval_velocities :
    (∀ i j, aeval (point b 0 0) (labelJet d bx qx i j) = 0) ∧
    ∀ i j, aeval (point b 0 0) (second d bx qx tx i j) = 0 := by
  let L := aeval (R := ℂ) (point b 0 0)
  have hb : L ∘ bx = b := by funext i; simp [L,bx,point]
  have hq : L ∘ qx = 0 := by funext i; simp [L,qx,point]
  have ht : L ∘ tx = 0 := by funext i; simp [L,tx,point]
  constructor
  · intro i j
    change L _ = 0
    rw [map_jet,hb,hq,still]
    rfl
  · have e := map_second L d bx qx tx
    rw [hb,hq,ht,second_zero still] at e
    exact fun i j => congrFun (congrFun e i) j

end
end Ericksen.AppendixJ.Jet
