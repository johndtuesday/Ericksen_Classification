import Ericksen.PolarLineStrainReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open Asymptotics

/-- The two already measured horizontal phase components along a test line. -/
def poleLinePhase {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (a : Fin 2)
    (z : PoleTestSite e s) (t : ℝ) :=poleCartesianPhase (placed (poleTestFrame g z).chart)
      (polarRulerGenerator c.material U) c.spatial (poleTestLine z t) (basisVector a)

/-- The plane chart at fixed signed height and the physical three-dimensional
Cartesian test line parametrize exactly the same points. -/
theorem pole_test_plane_line {e s} (z : PoleTestSite e s) (t : ℝ) :
    (![0,0,Real.cos z.1.val.val.val.1]:V)+sliceMap (poleShellPlanarPoint z.1.val.val+t • basisVector z.2)=poleTestLine z t := by
  ext k;fin_cases k <;> rcases z with ⟨v,j⟩ <;> fin_cases j <;>
    simp [poleShellPlanarPoint,poleTestLine,sliceMap,basisVector,tubeLogPosition,cyl,poleUnitLabel]

/-- On all sufficiently small caps the horizontal phase has uniformly
linear value and bounded true derivative along both Cartesian lines. -/
theorem pole_horizontal_phase_line_jets {d c q U spinRate S e} (g : DevelopedPolarFamily d c q U spinRate S)
    (E : PoleVerifiedPhaseBounds g e) :
    ∃ η>0,∀ s : ℝ,s≤η → ∀ a : Fin 2,PoleLineJet poleTestRadius poleTestRadius (poleLinePhase (e:=e) (s:=s) g a) := by
  obtain ⟨η,pη,B,pB,cap⟩:=E.derivative
  obtain ⟨C,_,rate,_⟩:=E.transverse
  obtain ⟨_,_,bd⟩:=E.shell.bounded
  have linear:=pole_shell_linear_values g e (fun w=>bd w.val) rate
  refine ⟨η,pη,?_⟩;intro s small a
  have diff (z : PoleTestSite e s) : HasDerivAt (poleLinePhase g a z)
      ((poleShellPhaseJac g z.1.val.val) (basisVector z.2) a) 0:=by
    let v:=z.1.val.val
    let p:=poleShellPlanarPoint v
    let A:=poleHorizontalPhase (placed (poleTestFrame g z).chart) (polarRulerGenerator c.material U) c.spatial (Real.cos v.val.1)
    have reg:=(cap z.1.val (z.1.property.trans small)).1
    have eq : (fun t : ℝ=>A (p+t • basisVector z.2) a)=poleLinePhase g a z:=by
      funext t;change poleCartesianPhase _ _ _ _ _=poleCartesianPhase _ _ _ _ _;rw [pole_test_plane_line]
    rw [←eq]
    have lin : HasDerivAt (fun t : ℝ=>p+t • basisVector z.2) (basisVector z.2) 0:=by
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basisVector z.2 : P)).const_add p)
    have comp:=(reg.hasFDerivAt.comp_hasDerivAt_of_eq 0 lin (by simp [p,v]))
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2=>ℝ) a).hasFDerivAt.comp_hasDerivAt 0 comp
  refine ⟨fun z=>(diff z).differentiableAt,isBigO_top.mpr ⟨C,?_⟩,isBigO_top.mpr ⟨B,?_⟩⟩
  · intro z;rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pole_test_radii z).1]
    let v:=poleDevelopedCartesian g (poleUnitLabel z.1.val.val)
    have atzero : poleLinePhase g a z 0=v a:=by simp [poleLinePhase,v,poleDevelopedCartesian,poleTestLine,poleTestFrame]
    have len : |v a|≤polePlaneAmplitude v:=by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp;rw [sq_abs,Real.sq_sqrt (by positivity)]
      fin_cases a <;> dsimp <;> nlinarith only [sq_nonneg (v 0),sq_nonneg (v 1)]
    rw [atzero];exact len.trans (linear z.1.val)
  · intro z;rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (pole_test_radii z).1,(diff z).deriv,mul_comm B]
    apply mul_le_mul_of_nonneg_left _ (pole_test_radii z).1.le
    let J:=poleShellPhaseJac g z.1.val.val
    have unit : ‖(basisVector z.2 : P)‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k=>by simp [basisVector];split <;> norm_num
    exact (show |J (basisVector z.2) a|≤‖J (basisVector z.2)‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (J (basisVector z.2)) a).trans
      ((J.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) unit).trans (cap _ (z.1.property.trans small)).2))

/-- At a regular matched point, multiplying the Cartesian phase by the
true target speed squared gives the horizontal part of C v minus R v.
If the target speed vanishes its whole pullback column vanishes as well. -/
theorem pole_metric_phase_residual (F : V→V) (Y D : Generator 1) (x : V) (df : DifferentiableAt ℝ F x)
    (matchF : fderiv ℝ F x (Y.field x)=D.field (F x)) (a : Fin 2) :
    let v:=Y.field x
    let C:=pullMetric F x
    let Q:=dot v (C.mulVec v)
    C.mulVec v a.castSucc-Q/dot v v*v a.castSucc=Q*poleCartesianPhase F Y D x (basisVector a) := by
  intro v C Q
  let u:=fderiv ℝ F x v
  have energy : dot u u=Q:=pole_metric_pair F x v v df
  have lift : sliceMap (basisVector a)=basisVector a.castSucc:=by ext k;fin_cases a <;> fin_cases k <;> rfl
  have pair : dot u (fderiv ℝ F x (basisVector a.castSucc))=C.mulVec v a.castSucc:=by
    rw [show dot u _=dot (fderiv ℝ F x (basisVector a.castSucc)) u from dotProduct_comm ..,pole_metric_pair F x _ _ df]
    simp [dot,basisVector,C]
  simp only [poleCartesianPhase,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,pole_velocity_form_apply,lift,←matchF]
  change _=Q*(dot u (fderiv ℝ F x (basisVector a.castSucc))/dot u u-dot v (basisVector a.castSucc)/dot v v)
  rw [pair,energy,show dot v (basisVector a.castSucc)=v a.castSucc by simp [dot,basisVector]]
  by_cases h : Q=0
  · have zero : u=0:=dotProduct_self_eq_zero.mp (energy.trans h)
    rw [zero] at pair
    have col : C.mulVec v a.castSucc=0:=by simpa [dot] using pair.symm
    simp [h,col]
  · rw [mul_sub,show Q*(C.mulVec v a.castSucc/Q)=C.mulVec v a.castSucc by field_simp];ring

end
end Ericksen.Plane.Dilation
