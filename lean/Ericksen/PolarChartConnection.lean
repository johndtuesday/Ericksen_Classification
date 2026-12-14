import Ericksen.PolarLogCovector
import Ericksen.PolarRealizedBalance

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The Euclidean orbit covector at velocity v, evaluated before restricting
it to a horizontal section. Its coefficient on w is (v·w)/(v·v). -/
def poleVelocityForm (v : V) : V→L[ℝ]ℝ :=
  (dot v v)⁻¹ • ∑ i,v i • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) i)

/-- Evaluation of the velocity covector agrees with the metric expression. -/
theorem pole_velocity_form_apply (v w : V) : poleVelocityForm v w=dot v w/dot v v := by
  simp [poleVelocityForm,dot,Fin.sum_univ_three,div_eq_mul_inv,mul_comm];ring

/-- The Cartesian horizontal difference between the pullback of the target
orbit covector and the source orbit covector of a specified placement germ. -/
def poleCartesianPhase (F : V→V) (Y D : Generator 1) (y : V) : P→L[ℝ]ℝ :=
  ((poleVelocityForm (D.field (F y))).comp (fderiv ℝ F y)-poleVelocityForm (Y.field y)).comp sliceMap

/-- Pullback of an arbitrary planar linear form uses its evaluations on the
two Cartesian basis vectors, including after scalar normalization. -/
theorem pole_log_covector_linear (x : P) (L : P→L[ℝ]ℝ) (u : ℝ) :
    poleLogCovector x (fun i=>u*L (basisVector i))=fun i=>u*L (dir (basisVector i) (planar 1 0) x) := by
  funext i;let z:=dir (basisVector i) (planar 1 0) x
  have decomp : z=z 0 • basisVector 0+z 1 • basisVector 1:=by ext k;fin_cases k <;> simp [basisVector]
  change dotProduct (fun j=>u*L (basisVector j)) z=u*L z
  conv_rhs => rw [decomp,map_add,map_smul,map_smul]
  simp [dotProduct,Fin.sum_univ_two];ring

/-- Relative connection read from a chart on a pole-distance zoom. The
target displacement and the generator time both use the same physical scale. -/
def poleChartZoomPhase (F : V→V) (Y D : Generator 1) (source target : V) (δ : ℝ) (x : P) : P :=
  let X:=sliceMap ∘ planar 1 0
  let Z:=fun w=>δ⁻¹ • (F (source+δ • X w)-target)
  properConnection D (D.field target) δ Z x-properConnection Y (Y.field source) δ X x

/-- The relative finite chart connection in the normalized zoom is exactly
the log pullback of the physical Cartesian connection. The chosen target
origin cancels, and no residual power of the zoom scale appears. -/
theorem pole_chart_zoom_reading (F : V→V) (Y D : Generator 1) (s t : V) {δ : ℝ} (nz : δ≠0)
    (x : P) (u : ℝ) (df : DifferentiableAt ℝ F (s+δ • sliceMap (planar 1 0 x))) :
    u • poleChartZoomPhase F Y D s t δ x=
      poleLogCovector x (fun i=>u*poleCartesianPhase F Y D (s+δ • sliceMap (planar 1 0 x)) (basisVector i)) := by
  let X:=sliceMap ∘ planar 1 0
  let y:=s+δ • X x
  let Z:=fun w=>δ⁻¹ • (F (s+δ • X w)-t)
  have dx:=sliceMap.hasFDerivAt.comp x (planar_area 1 0 x).1.hasFDerivAt
  have rest:= (dx.const_smul δ).const_add s
  have dz:=((df.hasFDerivAt.comp x rest).sub_const t).const_smul δ⁻¹
  have J (i : Fin 2) : dir (basisVector i) Z x=fderiv ℝ F y (dir (basisVector i) X x):=by
    change fderiv ℝ Z x _=_
    rw [show fderiv ℝ Z x=_ from dz.fderiv]
    simp [dir,show fderiv ℝ X x=_ from dx.fderiv,ContinuousLinearMap.comp_apply,y,X,smul_smul,nz]
  have T : properSectionVelocity D (D.field t) δ Z x=D.field (F y):=by
    rw [properSectionVelocity,←proper_zoom_velocity];simp [Z,y,smul_smul,nz]
  have S : properSectionVelocity Y (Y.field s) δ X x=Y.field y:=(proper_zoom_velocity ..).symm
  rw [pole_log_covector_linear]
  funext i
  let vt:=properSectionVelocity D (D.field t) δ Z x
  let vs:=properSectionVelocity Y (Y.field s) δ X x
  change u*(dot vt (dir (basisVector i) Z x)/dot vt vt-dot vs (dir (basisVector i) X x)/dot vs vs)=_
  dsimp only [vt,vs]
  simp only [T,S,J,poleCartesianPhase,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,pole_velocity_form_apply]
  rw [show dir (basisVector i) X x=sliceMap (dir (basisVector i) (planar 1 0) x) from DFunLike.congr_fun dx.fderiv _]
  rfl

end
end Ericksen.Plane.Dilation
