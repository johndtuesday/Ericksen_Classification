import Ericksen.MaterialClosedCircle
import Ericksen.SectionMaterialJacobian

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The last spatial rate block reads the derivative of the recentered inverse
placement, with Cartesian input in the column index. -/
theorem material_inverse_rate_entry (d : V) (X : RulerData) (i j : Fin 3) :
    inverseMatrix d X i j=(cartesianRate d j X).2.2.2 i := by
  change inverseProjection (cartesianDifferential d X (basisVector j)) i=_
  rw [cartesianDifferential_basis];rfl

/-- Reparameterize the spatial state by actual material displacement and
append the recentered forward placement. The adjugate supplies the Jacobian
on a unit-volume germ, including when its frame bracket vanishes. -/
def materialRulerRate (d : V) (j : Fin 3) (Z : RulerData × V) : RulerData × V :=
  let col:=fun i=>(inverseMatrix d Z.1).adjugate i j
  (∑ i,col i • cartesianRate d i Z.1,col)

/-- All three material-coordinate rates have analytic lifts on continuous
paths, by the cofactor formula and polynomial operations on the spatial rates. -/
def materialRulerArcLift (d : V) (j : Fin 3) : AnalyticArcLift (materialRulerRate d j) := by
  let rates (i : Fin 3):= (cartesianArcLift d i).comp (AnalyticArcLift.linear (ContinuousLinearMap.fst ℝ RulerData V))
  let lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : RulerData →L[ℝ] E) (i : Fin 3):=(AnalyticArcLift.linear T).comp (rates i)
  let coord (i k : Fin 3):=lin ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp inverseProjection) k
  have existsCol (i : Fin 3) : Nonempty (AnalyticArcLift (fun Z : RulerData × V=>(inverseMatrix d Z.1).adjugate i j)) := by
    rw [show (fun Z : RulerData × V=>(inverseMatrix d Z.1).adjugate i j)=_ from funext fun Z=>congrFun (congrFun (adjugate_fin_three _) i) j]
    simp only [material_inverse_rate_entry]
    fin_cases i <;> fin_cases j <;> constructor <;> first
      | exact ((coord _ _).mul (coord _ _)).sub ((coord _ _).mul (coord _ _))
      | exact ((coord _ _).mul (coord _ _)).neg.add ((coord _ _).mul (coord _ _))
  let col (i : Fin 3):=(existsCol i).some
  let read (T : RulerData →L[ℝ] ℝ):=AnalyticArcLift.sum fun i=>(col i).mul (lin T i)
  let st:=AnalyticArcLift.pi fun k : Fin 17=>read ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ _ _))
  let l₁:RulerData →L[ℝ] RulerColumns:=(ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let l₂:RulerData →L[ℝ] RulerColumns:=(ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let cols (A : RulerData →L[ℝ] RulerColumns):=AnalyticArcLift.pi fun a : Fin 3=>AnalyticArcLift.pi fun b : Fin 3=>
    read ((ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.proj a).comp A))
  let last:=AnalyticArcLift.pi fun i : Fin 3=>read ((ContinuousLinearMap.proj i).comp inverseProjection)
  convert (st.pair ((cols l₁).pair ((cols l₂).pair last))).pair (AnalyticArcLift.pi col) using 1

end
end Ericksen.Plane.Dilation
