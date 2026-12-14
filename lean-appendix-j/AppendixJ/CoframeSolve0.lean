import AppendixJ.CoframeData

namespace Ericksen.AppendixJ
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
variable {s u : ℂ} {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
  (sp : SimpleRuler s 1 u) (h : SpatialCoframe s u x F)

include sp h in
theorem SpatialCoframe.read_0_0 :
    F 0 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 0 := by
  have z2 : constantCoeff (F.col 0) 1 2 2 + constantCoeff (F.col 1) 2 0 2 + constantCoeff (F.col 2) 0 1 2 + constantJacobi x 2 = 0 := h.jacobi 2
  have z8 : spatialCurvature x F ![1,1,1] 0 2 1 2 = 0 := h.first.2.2.2.2.2
  have z14 : spatialCurvature x F ![s,1,u] 0 2 1 2 = 0 := h.second.2.2.2.2.2
  have z15 : constantForce (F.col 0) 0 1 - constantForce (F.col 1) 0 0 - constantCurl x 0 0 1 = 0 := sub_eq_zero.mpr (h.curl 0 0 1 (by decide))
  have z18 : constantForce (F.col 0) 1 1 - constantForce (F.col 1) 1 0 - constantCurl x 1 0 1 = 0 := sub_eq_zero.mpr (h.curl 1 0 1 (by decide))
  apply sub_eq_zero.mp
  trans (-1/2) * (constantCoeff (F.col 0) 1 2 2 + constantCoeff (F.col 1) 2 0 2 + constantCoeff (F.col 2) 0 1 2 + constantJacobi x 2) +
      (-(1)/((1) - (u))) * (spatialCurvature x F ![1,1,1] 0 2 1 2) +
      ((u)/((1) - (u))) * (spatialCurvature x F ![s,1,u] 0 2 1 2) +
      (-1/2) * (constantForce (F.col 0) 0 1 - constantForce (F.col 1) 0 0 - constantCurl x 0 0 1) +
      (1/2) * (constantForce (F.col 0) 1 1 - constantForce (F.col 1) 1 0 - constantCurl x 1 0 1)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    field_simp (config := {maxDischargeDepth := 32}) [sp.a,sp.c,sub_ne_zero.mpr sp.ab,sub_ne_zero.mpr sp.bc,sub_ne_zero.mpr sp.ca.symm]
    ring
  · simp only [z2,z8,z14,z15,z18,mul_zero,add_zero]

include sp h in
theorem SpatialCoframe.read_0_1 :
    F 1 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 1 := by
  have z3 : spatialCurvature x F ![1,1,1] 0 1 1 0 = 0 := h.first.1
  have z9 : spatialCurvature x F ![s,1,u] 0 1 1 0 = 0 := h.second.1
  apply sub_eq_zero.mp
  trans ((s)/((s) - (1))) * (spatialCurvature x F ![1,1,1] 0 1 1 0) +
      (-(s)/((s) - (1))) * (spatialCurvature x F ![s,1,u] 0 1 1 0)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    field_simp (config := {maxDischargeDepth := 32}) [sp.a,sp.c,sub_ne_zero.mpr sp.ab,sub_ne_zero.mpr sp.bc,sub_ne_zero.mpr sp.ca.symm]
    ring
  · simp only [z3,z9,mul_zero,add_zero]

include sp h in
theorem SpatialCoframe.read_0_2 :
    F 2 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 2 := by
  have z0 : constantCoeff (F.col 0) 1 2 0 + constantCoeff (F.col 1) 2 0 0 + constantCoeff (F.col 2) 0 1 0 + constantJacobi x 0 = 0 := h.jacobi 0
  have z6 : spatialCurvature x F ![1,1,1] 0 1 2 0 = 0 := h.first.2.2.2.1
  have z12 : spatialCurvature x F ![s,1,u] 0 1 2 0 = 0 := h.second.2.2.2.1
  have z17 : constantForce (F.col 1) 0 2 - constantForce (F.col 2) 0 1 - constantCurl x 0 1 2 = 0 := sub_eq_zero.mpr (h.curl 0 1 2 (by decide))
  apply sub_eq_zero.mp
  trans (((s) - (1))/((1) - (u))) * (constantCoeff (F.col 0) 1 2 0 + constantCoeff (F.col 1) 2 0 0 + constantCoeff (F.col 2) 0 1 0 + constantJacobi x 0) +
      (2*(1)/((1) - (u))) * (spatialCurvature x F ![1,1,1] 0 1 2 0) +
      (-2*(s)/((1) - (u))) * (spatialCurvature x F ![s,1,u] 0 1 2 0) +
      (((s) - (1))/((1) - (u))) * (constantForce (F.col 1) 0 2 - constantForce (F.col 2) 0 1 - constantCurl x 0 1 2)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    field_simp (config := {maxDischargeDepth := 32}) [sp.a,sp.c,sub_ne_zero.mpr sp.ab,sub_ne_zero.mpr sp.bc,sub_ne_zero.mpr sp.ca.symm]
    ring
  · simp only [z0,z6,z12,z17,mul_zero,add_zero]

include h in
theorem SpatialCoframe.read_0_3 :
    F 3 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 3 := by
  have z16 : constantForce (F.col 0) 0 2 - constantForce (F.col 2) 0 0 - constantCurl x 0 0 2 = 0 := sub_eq_zero.mpr (h.curl 0 0 2 (by decide))
  apply sub_eq_zero.mp
  trans (-1) * (constantForce (F.col 0) 0 2 - constantForce (F.col 2) 0 0 - constantCurl x 0 0 2)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    ring
  · simp only [z16,mul_zero,add_zero]

include sp h in
theorem SpatialCoframe.read_0_4 :
    F 4 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 4 := by
  have z0 : constantCoeff (F.col 0) 1 2 0 + constantCoeff (F.col 1) 2 0 0 + constantCoeff (F.col 2) 0 1 0 + constantJacobi x 0 = 0 := h.jacobi 0
  have z6 : spatialCurvature x F ![1,1,1] 0 1 2 0 = 0 := h.first.2.2.2.1
  have z12 : spatialCurvature x F ![s,1,u] 0 1 2 0 = 0 := h.second.2.2.2.1
  have z17 : constantForce (F.col 1) 0 2 - constantForce (F.col 2) 0 1 - constantCurl x 0 1 2 = 0 := sub_eq_zero.mpr (h.curl 0 1 2 (by decide))
  apply sub_eq_zero.mp
  trans (-((s) - (u))/((1) - (u))) * (constantCoeff (F.col 0) 1 2 0 + constantCoeff (F.col 1) 2 0 0 + constantCoeff (F.col 2) 0 1 0 + constantJacobi x 0) +
      (-2*(u)/((1) - (u))) * (spatialCurvature x F ![1,1,1] 0 1 2 0) +
      (2*(s)/((1) - (u))) * (spatialCurvature x F ![s,1,u] 0 1 2 0) +
      (-((s) - (u))/((1) - (u))) * (constantForce (F.col 1) 0 2 - constantForce (F.col 2) 0 1 - constantCurl x 0 1 2)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    field_simp (config := {maxDischargeDepth := 32}) [sp.a,sp.c,sub_ne_zero.mpr sp.ab,sub_ne_zero.mpr sp.bc,sub_ne_zero.mpr sp.ca.symm]
    ring
  · simp only [z0,z6,z12,z17,mul_zero,add_zero]

include sp h in
theorem SpatialCoframe.read_0_5 :
    F 5 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 5 := by
  have z4 : spatialCurvature x F ![1,1,1] 0 2 2 0 = 0 := h.first.2.1
  have z10 : spatialCurvature x F ![s,1,u] 0 2 2 0 = 0 := h.second.2.1
  apply sub_eq_zero.mp
  trans ((s)/((s) - (u))) * (spatialCurvature x F ![1,1,1] 0 2 2 0) +
      (-(s)/((s) - (u))) * (spatialCurvature x F ![s,1,u] 0 2 2 0)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    field_simp (config := {maxDischargeDepth := 32}) [sp.a,sp.c,sub_ne_zero.mpr sp.ab,sub_ne_zero.mpr sp.bc,sub_ne_zero.mpr sp.ca.symm]
    ring
  · simp only [z4,z10,mul_zero,add_zero]

include h in
theorem SpatialCoframe.read_0_6 :
    F 6 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 6 := by
  have z0 : constantCoeff (F.col 0) 1 2 0 + constantCoeff (F.col 1) 2 0 0 + constantCoeff (F.col 2) 0 1 0 + constantJacobi x 0 = 0 := h.jacobi 0
  have z17 : constantForce (F.col 1) 0 2 - constantForce (F.col 2) 0 1 - constantCurl x 0 1 2 = 0 := sub_eq_zero.mpr (h.curl 0 1 2 (by decide))
  apply sub_eq_zero.mp
  trans (1) * (constantCoeff (F.col 0) 1 2 0 + constantCoeff (F.col 1) 2 0 0 + constantCoeff (F.col 2) 0 1 0 + constantJacobi x 0) +
      (-1) * (constantForce (F.col 1) 0 2 - constantForce (F.col 2) 0 1 - constantCurl x 0 1 2)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    ring
  · simp only [z0,z17,mul_zero,add_zero]

include h in
theorem SpatialCoframe.read_0_7 :
    F 7 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 7 := by
  have z19 : constantForce (F.col 0) 1 2 - constantForce (F.col 2) 1 0 - constantCurl x 1 0 2 = 0 := sub_eq_zero.mpr (h.curl 1 0 2 (by decide))
  apply sub_eq_zero.mp
  trans (-1) * (constantForce (F.col 0) 1 2 - constantForce (F.col 2) 1 0 - constantCurl x 1 0 2)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    ring
  · simp only [z19,mul_zero,add_zero]

include sp h in
theorem SpatialCoframe.read_0_8 :
    F 8 0 = labelJet ![s,1,u] (bracketHead x) (frameSix x) 0 8 := by
  have z2 : constantCoeff (F.col 0) 1 2 2 + constantCoeff (F.col 1) 2 0 2 + constantCoeff (F.col 2) 0 1 2 + constantJacobi x 2 = 0 := h.jacobi 2
  have z8 : spatialCurvature x F ![1,1,1] 0 2 1 2 = 0 := h.first.2.2.2.2.2
  have z14 : spatialCurvature x F ![s,1,u] 0 2 1 2 = 0 := h.second.2.2.2.2.2
  have z15 : constantForce (F.col 0) 0 1 - constantForce (F.col 1) 0 0 - constantCurl x 0 0 1 = 0 := sub_eq_zero.mpr (h.curl 0 0 1 (by decide))
  have z18 : constantForce (F.col 0) 1 1 - constantForce (F.col 1) 1 0 - constantCurl x 1 0 1 = 0 := sub_eq_zero.mpr (h.curl 1 0 1 (by decide))
  apply sub_eq_zero.mp
  trans (-1/2) * (constantCoeff (F.col 0) 1 2 2 + constantCoeff (F.col 1) 2 0 2 + constantCoeff (F.col 2) 0 1 2 + constantJacobi x 2) +
      (-(1)/((1) - (u))) * (spatialCurvature x F ![1,1,1] 0 2 1 2) +
      ((u)/((1) - (u))) * (spatialCurvature x F ![s,1,u] 0 2 1 2) +
      (-1/2) * (constantForce (F.col 0) 0 1 - constantForce (F.col 1) 0 0 - constantCurl x 0 0 1) +
      (-1/2) * (constantForce (F.col 0) 1 1 - constantForce (F.col 1) 1 0 - constantCurl x 1 0 1)
  · obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
    simp [spatialCurvature,constantJacobi,constantCurvature,constantGamma,constantCoeff,
      constantCurl,constantForce,Matrix.col,Fin.sum_univ_succ,labelJet,labelPart,labelSymbol,
      labelRatio,labelIndex,finProdFinEquiv,bracketHead,Fin.castAdd,
      smul_eq_mul,show frameSix x 0 = _ from a,show frameSix x 1 = _ from b,
      show frameSix x 2 = _ from c,show frameSix x 3 = _ from d,
      show frameSix x 4 = _ from e,show frameSix x 5 = _ from f]
    field_simp (config := {maxDischargeDepth := 32}) [sp.a,sp.c,sub_ne_zero.mpr sp.ab,sub_ne_zero.mpr sp.bc,sub_ne_zero.mpr sp.ca.symm]
    ring
  · simp only [z2,z8,z14,z15,z18,mul_zero,add_zero]

end Ericksen.AppendixJ
