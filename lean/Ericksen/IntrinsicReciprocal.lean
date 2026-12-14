import Ericksen.HorizontalDualNorm
import Ericksen.RestoredFlow

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame KillingFlow

/-- Physical orbit-time reading on a Cartesian displacement. -/
def orbitTime (s : Generator 0) (x w : V) : ℝ := dot (s.field x) w / dot (s.field x) (s.field x)

/-- Physical target reciprocal computed from the time forms of both original
generators and the actual Cartesian derivative of the inverse deformation. -/
def intrinsicReciprocal (c : Chart) (s t : Generator 0) (y : V) : ℝ :=
  let u:=inverseCoord c y
  let b (i : Fin 3):=orbitTime t y (basisVector i)-orbitTime s u (fderiv ℝ (inverseCoord c) y (basisVector i))
  (Real.sqrt (dot (t.field y) (t.field y)*dot b b))⁻¹

private def timeForm (g : Generator 0) (y : V) : V →L[ℝ] ℝ:=
  (dot (g.field y) (g.field y))⁻¹ • axisForm (g.field y)

private theorem timeForm_apply (g : Generator 0) (y w : V) : timeForm g y w=orbitTime g y w:=by
  simp [timeForm,orbitTime,axisForm_apply,div_eq_mul_inv,mul_comm]

private theorem physical_flow_velocity (s : OrbitSection) (z : V) :
    s.generator.field (undilate s.origin s.scale (s.flowChart z))=
      linearPart s.zoomGenerator (z 2) (s.velocity (orbitProjection z)) := by
  rw [←restored_generator]
  exact (velocity_transport s.zoomGenerator _ _).trans (congrArg _ (section_generator s _))

/-- In the two label directions the physical time form reads the finite
section connection. In the time direction it reads one. All three identities
hold at arbitrary finite orbital time over the specified regular label. -/
theorem time_readings_at_flow (s : OrbitSection) (z : V)
    (df : DifferentiableAt ℝ s.position (orbitProjection z)) (nz : s.speed (orbitProjection z)≠0) (i : Fin 3) :
    orbitTime s.generator (undilate s.origin s.scale (s.flowChart z))
      (fderiv ℝ s.flowChart z (basisVector i))=
        ![s.connection (orbitProjection z) 0,s.connection (orbitProjection z) 1,1] i := by
  rw [orbitTime,physical_flow_velocity,flow_chart_derivative s z _ df,dot_preserved,dot_preserved]
  have first (j : Fin 2) : orbitProjection (basisVector j.castSucc)=basisVector j:=by
    funext k; fin_cases j <;> fin_cases k <;> rfl
  have time (j : Fin 2) : (basisVector j.castSucc : V) 2=0:=by fin_cases j <;> rfl
  let x:=orbitProjection z
  have row (j : Fin 2) :
      dot (s.velocity x) (fderiv ℝ s.position x (orbitProjection (basisVector j.castSucc))+
        (basisVector j.castSucc : V) 2 • s.velocity x)/s.speed x=s.connection x j := by
    rw [first,time,zero_smul,add_zero]; rfl
  fin_cases i
  · exact row 0
  · exact row 1
  · change dot (s.velocity x) (fderiv ℝ s.position x (orbitProjection (basisVector (2:Fin 3)))+
        (1:ℝ) • s.velocity x)/s.speed x=1
    rw [show orbitProjection (basisVector (2:Fin 3))=0 by funext j; fin_cases j <;> rfl,map_zero,zero_add,one_smul]
    exact div_self nz


private theorem coeff_on_column (L : V →L[ℝ] ℝ) (f : V → V) (z : V)
    (df : DifferentiableAt ℝ f z) (i : Fin 3) :
    (chartJac f z).transpose.mulVec (fun j => L (basisVector j)) i=L (fderiv ℝ f z (basisVector i)) := by
  rw [chartJac_eq df]
  let v:=fderiv ℝ f z (basisVector i)
  change ∑ j,v j*L (basisVector j)=L v
  conv_rhs => rw [←Cartesian.basis_sum v,map_sum]
  simp

/-- At a point of finite flow-chart agreement, pull the two orbit-time forms
back to the same three columns. Their difference annihilates the time column
and gives the measured connection difference on the label columns. The dual
horizontal Gram identity then gives the intrinsic scalar. -/
theorem intrinsic_reciprocal_at_flow (c : Chart) (s t : OrbitSection) (z : V)
    (scale : t.scale=s.scale) (nz : t.scale≠0)
    (rs : ContDiffAt ℝ 1 s.position (orbitProjection z)) (rt : ContDiffAt ℝ 1 t.position (orbitProjection z))
    (ps : s.speed (orbitProjection z)≠0) (pt : t.speed (orbitProjection z)≠0)
    (metric : discr (t.metric (orbitProjection z))≠0)
    (df : DifferentiableAt ℝ (inverseCoord c) (undilate t.origin t.scale (t.flowChart z)))
    (agree : (fun v => inverseCoord c (undilate t.origin t.scale (t.flowChart v))) =ᶠ[𝓝 z]
      fun v => undilate s.origin s.scale (s.flowChart v)) :
    intrinsicReciprocal c s.generator t.generator (undilate t.origin t.scale (t.flowChart z))=
      (sectionZoom s t).reciprocalAmplitude (orbitProjection z) := by
  let x:=orbitProjection z
  let y:=undilate t.origin t.scale (t.flowChart z)
  let u:=inverseCoord c y
  let L:=timeForm t.generator y-(timeForm s.generator u).comp (fderiv ℝ (inverseCoord c) y)
  let l : V:=fun j => L (basisVector j)
  let A:=chartJac t.flowChart z
  have ds:=(flow_chart_regular s z 1 rs).differentiableAt le_rfl
  have dt:=(flow_chart_regular t z 1 rt).differentiableAt le_rfl
  have val : u=undilate s.origin s.scale (s.flowChart z):=agree.self_of_nhds
  have jac:=restored_flow_derivative t s (inverseCoord c) z scale nz dt ds df agree
  have readings : A.transpose.mulVec l=![((sectionZoom s t).b x) 0,((sectionZoom s t).b x) 1,0] := by
    funext i
    rw [show A.transpose.mulVec l i=L (fderiv ℝ t.flowChart z (basisVector i)) from coeff_on_column L _ _ dt i]
    change timeForm t.generator y _-timeForm s.generator u (fderiv ℝ (inverseCoord c) y _)=_
    rw [timeForm_apply,timeForm_apply,val,jac,time_readings_at_flow t _ (rt.differentiableAt le_rfl) pt,
      time_readings_at_flow s _ (rs.differentiableAt le_rfl) ps]
    fin_cases i <;> simp [sectionZoom,x]
  have unit : IsUnit A:=by
    apply (isUnit_iff_isUnit_det _).2
    rw [isUnit_iff_ne_zero,show A.det=t.density x from flow_chart_det t z (rt.differentiableAt le_rfl)]
    intro h
    have sq:=density_square t x pt
    rw [h,zero_pow (by decide : 2≠0)] at sq
    exact mul_ne_zero pt metric sq.symm
  have norm:=horizontal_dual_square A (t.metric x) (t.speed x) (t.connection x) ((sectionZoom s t).b x) l
    unit (flow_chart_gram t z (rt.differentiableAt le_rfl) pt) metric readings
  have coeff (j : Fin 3) : l j=orbitTime t.generator y (basisVector j)-orbitTime s.generator u
      (fderiv ℝ (inverseCoord c) y (basisVector j)):=by
    change timeForm t.generator y (basisVector j)-timeForm s.generator u
      (fderiv ℝ (inverseCoord c) y (basisVector j))=_
    simp only [timeForm_apply]
  have sp : dot (t.generator.field y) (t.generator.field y)=t.speed x:=by
    dsimp only [y]; rw [physical_flow_velocity,dot_preserved]; rfl
  change (Real.sqrt (_*dot _ _))⁻¹=(Real.sqrt (t.speed x*quad _ _))⁻¹
  rw [←funext coeff,sp,norm]
  rfl

end
end Ericksen.Plane
