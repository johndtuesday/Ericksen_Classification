import Ericksen.PolarStrainPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- At a lifted section point choose its actual developed placement germ.
The target section is based at the image of that very point. Its values
away from the point are used only on the domain of this representative. -/
def poleTargetSectionAt {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (δ h : ℝ) (k : ℤ) (x : P) : OrbitSection :=
  let y:=poleZoomLabel δ h k (sliceMap x)
  let f:=g.frame y
  poleImageSection (poleSourceSection δ h) (placed f.chart) f.point

/-- At the actual point of every finite developed section, the target has
the same signed density as the source. Its speed, mixed row and complete
tangent Gram are read directly from the reciprocal pole-distance strain. -/
theorem pole_target_point_readings {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (x : P) :
    let s:=properOrbitReading (polarRulerGenerator c.material U) (poleSourceSection δ h) x
    let t:=properOrbitReading c.spatial (poleTargetSectionAt g δ h k x) x
    let M:=Inv.inv (α:=Mat) (poleZoomStrain g δ h k (sliceMap x))
    t.density x=h*(Real.exp (x 0))^2 ∧ t.speed x=dot (s.velocity x) (M.mulVec (s.velocity x)) ∧
    (∀ i,t.mixed i x=dot (s.velocity x) (M.mulVec (s.tangent i x))) ∧
    ∀ i j,dot (t.tangent i x) (t.tangent j x)=dot (s.tangent i x) (M.mulVec (s.tangent j x)) := by
  intro s t M
  let y:=poleZoomLabel δ h k (sliceMap x)
  let f:=g.frame y
  have mark : physicalPoint (poleSourceSection δ h) x=f.chart.base.coords:=(pole_source_restores pd h k x).trans (g.mark y).symm
  have df : DifferentiableAt ℝ (placed f.chart) f.chart.base.coords:=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
  obtain ⟨_,_,mem,_,vol⟩:=f.inc.1
  have ds : DifferentiableAt ℝ (poleSourceSection δ h).position x:=sliceMap.differentiableAt.comp x (planar_area 1 0 x).1
  have dta:=pole_paired_section_readings (poleSourceSection δ h) (placed f.chart) f.point
    (polarRulerGenerator c.material U) c.spatial x pd.ne' ds (mark.symm ▸ df) (mark.symm ▸ vol _ mem)
    (mark.symm ▸ (developed_frame_match g sc cd ort det spin phys y).self_of_nhds)
  dsimp only at dta
  rw [pole_source_restores pd h k x] at dta
  exact ⟨dta.1.trans (pole_source_readings c.material U ort det ω spin (sc ▸ c.source_zero) δ h x).2.1,dta.2⟩

/-- The horizontal log-coordinate tangent Gram in the original ruler equals
the corresponding pairings of the two actual finite source section columns. -/
theorem pole_source_log_pair (M : Mat) (Y : Generator 1) (δ h : ℝ) (x : P) (i j : Fin 2) :
    let s:=properOrbitReading Y (poleSourceSection δ h) x
    dot (s.tangent i x) (M.mulVec (s.tangent j x))=poleHorizontalMetric polePhysicalPose M (sliceMap x) i j := by
  intro s
  let F:=polePhysicalPose.act ∘ tubeLogPosition
  let J:=jac F (sliceMap x)
  have de : DifferentiableAt ℝ F (sliceMap x):=(polePhysicalPose.act_deriv _).differentiableAt.comp _ (tube_log_position_smooth.differentiable (by simp) _)
  have eq : F ∘ sliceMap=(poleSourceSection δ h).position:=by
    funext z;ext l;fin_cases l <;> simp [F,polePhysicalPose,Motion.act,poleSourceSection,tubeLogPosition,cyl,sliceMap,planar]
  have col (a : Fin 2) : J.mulVec (basisVector a.castSucc)=s.tangent a x:=by
    have sl : sliceMap (basisVector a)=basisVector a.castSucc:=by ext l;fin_cases a <;> fin_cases l <;> rfl
    have dz:=de.hasFDerivAt.comp x sliceMap.hasFDerivAt
    rw [eq] at dz
    change (jac F _).mulVec _=fderiv ℝ (poleSourceSection δ h).position x _
    rw [mat_action,dz.fderiv,ContinuousLinearMap.comp_apply,sl]
  rw [←col,←col]
  change dotProduct (J.mulVec _) (M.mulVec (J.mulVec _))=(J.transpose*M*J) i.castSucc j.castSucc
  rw [dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,mulVec_mulVec]
  simp [basisVector,mulVec,dotProduct]

end
end Ericksen.Plane.Dilation
