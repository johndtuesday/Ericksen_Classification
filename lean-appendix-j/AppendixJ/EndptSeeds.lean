import AppendixJ.MinusCore3
import AppendixJ.MinusCore5
import AppendixJ.MinusLower
import AppendixJ.QuadMiddle
import AppendixJ.QuadOrigin

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
open Minus (core3 core5)

theorem as1 (s u : ℂ) : Minus.source s u 1 = seedA s u := by
  change lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 3 = _
  dsimp [lower,lowerIndex,curlRows,pairAt,left,right,symbolCurl,labelIndex,
    finProdFinEquiv,labelSymbol,restore,seedA]
  simp only [← scale_eq,div_neg,neg_div]
  module

theorem gradeRow10 (s u : ℂ) :
    dilation (condition s u 3) = (4:ℂ) • condition s u 3 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow13 (s u : ℂ) :
    dilation (condition s u 6) = (4:ℂ) • condition s u 6 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow17 (s u : ℂ) :
    dilation (condition s u 10) = (4:ℂ) • condition s u 10 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow21 (s u : ℂ) :
    dilation (condition s u 14) = (4:ℂ) • condition s u 14 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow24 (s u : ℂ) :
    dilation (condition s u 17) = (4:ℂ) • condition s u 17 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow28 (s u : ℂ) :
    dilation (condition s u 21) = (4:ℂ) • condition s u 21 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow32 (s u : ℂ) :
    dilation (condition s u 25) = (4:ℂ) • condition s u 25 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow35 (s u : ℂ) :
    dilation (condition s u 28) = (4:ℂ) • condition s u 28 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow39 (s u : ℂ) :
    dilation (condition s u 32) = (4:ℂ) • condition s u 32 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow18 (s u : ℂ) :
    dilation (condition s u 11) = (4:ℂ) • condition s u 11 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem gradeRow29 (s u : ℂ) :
    dilation (condition s u 22) = (4:ℂ) • condition s u 22 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]


variable {s u a : ℂ} (spec : Angle.Simple s u)
include spec

theorem starts1 (a : ℂ) : Starts a (Minus.source s u 1) (qa a (gap s u) (Pivot.scale s u)) := by
  rw [as1]
  exact lowerA spec a

theorem starts6 (a : ℂ) : Starts a (Minus.source s u 6) (qb (gap s u) (Pivot.scale s u)) := by
  rw [Minus.source,stage6]
  exact lowerB spec a

theorem starts3 (a : ℂ) : Starts a (Minus.source s u 3) (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z) := by
  have h := Minus.lower3 spec a
  refine ⟨h.1,fun z => h.2 z,?_⟩
  rw [Minus.as3]
  exact Minus.readCore3 spec a

theorem starts5 (a : ℂ) : Starts a (Minus.source s u 5) (fun z => (Pivot.scale s u-1) * qb (gap s u) (Pivot.scale s u) z) := by
  have h := Minus.lower5 spec a
  refine ⟨h.1,fun z => h.2 z,?_⟩
  rw [Minus.as5]
  exact Minus.readCore5 spec a

theorem starts10 (a : ℂ) : Starts a (Minus.source s u 10) (Quadratic.next s u a 0 3 (qa a (gap s u) (Pivot.scale s u))) := by
  change Starts a (condition s u 3) _
  have e : condition s u 3 = spatial (metric s u) 0 (seedA s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,seedA,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts1 spec a
  rw [as1] at h
  exact propagate spec gradeA h 0

theorem starts13 (a : ℂ) : Starts a (Minus.source s u 13) (Quadratic.next s u a 0 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z)) := by
  change Starts a (condition s u 6) _
  have e : condition s u 6 = spatial (metric s u) 0 (core3 s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,core3,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts3 spec a
  rw [Minus.as3] at h
  exact propagate spec (Minus.gradeCore3 _ _) h 0

theorem starts17 (a : ℂ) : Starts a (Minus.source s u 17) (Quadratic.next s u a 0 3 (qb (gap s u) (Pivot.scale s u))) := by
  change Starts a (condition s u 10) _
  have e : condition s u 10 = spatial (metric s u) 0 (seedB s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,seedB,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts6 spec a
  rw [Minus.source,stage6] at h
  exact propagate spec gradeB h 0

theorem starts21 (a : ℂ) : Starts a (Minus.source s u 21) (Quadratic.next s u a 1 3 (qa a (gap s u) (Pivot.scale s u))) := by
  change Starts a (condition s u 14) _
  have e : condition s u 14 = spatial (metric s u) 1 (seedA s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,seedA,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts1 spec a
  rw [as1] at h
  exact propagate spec gradeA h 1

theorem starts24 (a : ℂ) : Starts a (Minus.source s u 24) (Quadratic.next s u a 1 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z)) := by
  change Starts a (condition s u 17) _
  have e : condition s u 17 = spatial (metric s u) 1 (core3 s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,core3,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts3 spec a
  rw [Minus.as3] at h
  exact propagate spec (Minus.gradeCore3 _ _) h 1

theorem starts28 (a : ℂ) : Starts a (Minus.source s u 28) (Quadratic.next s u a 1 3 (qb (gap s u) (Pivot.scale s u))) := by
  change Starts a (condition s u 21) _
  have e : condition s u 21 = spatial (metric s u) 1 (seedB s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,seedB,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts6 spec a
  rw [Minus.source,stage6] at h
  exact propagate spec gradeB h 1

theorem starts32 (a : ℂ) : Starts a (Minus.source s u 32) (Quadratic.next s u a 2 3 (qa a (gap s u) (Pivot.scale s u))) := by
  change Starts a (condition s u 25) _
  have e : condition s u 25 = spatial (metric s u) 2 (seedA s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,seedA,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts1 spec a
  rw [as1] at h
  exact propagate spec gradeA h 2

theorem starts35 (a : ℂ) : Starts a (Minus.source s u 35) (Quadratic.next s u a 2 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z)) := by
  change Starts a (condition s u 28) _
  have e : condition s u 28 = spatial (metric s u) 2 (core3 s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,core3,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts3 spec a
  rw [Minus.as3] at h
  exact propagate spec (Minus.gradeCore3 _ _) h 2

theorem starts39 (a : ℂ) : Starts a (Minus.source s u 39) (Quadratic.next s u a 2 3 (qb (gap s u) (Pivot.scale s u))) := by
  change Starts a (condition s u 32) _
  have e : condition s u 32 = spatial (metric s u) 2 (seedB s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,seedB,dsmul,add_assoc,add_comm,add_left_comm]
  rw [e]
  have h := starts6 spec a
  rw [Minus.source,stage6] at h
  exact propagate spec gradeB h 2

end
end Ericksen.AppendixJ.Ends
