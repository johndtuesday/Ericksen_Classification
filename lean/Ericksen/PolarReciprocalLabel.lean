import Ericksen.PolarAnalyticHelicity
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Metric Local Cartesian Phase Frame Compatibility Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- For a unit-volume ordered spectrum the adjugate diagonal has the same labels
and the reciprocal eigenvalues. -/
theorem pole_adjugate_diagonal {d : V} (pos : ∀ i,0<d i) (volume : ∏ i,d i=1) :
    (diagonal d).adjugate=diagonal (fun i=>(d i)⁻¹) := by
  let D:=diagonal d
  let E:=diagonal (fun i=>(d i)⁻¹)
  have inv : E*D=1:=by simp [D,E,diagonal_mul_diagonal,diagonal_one,(pos _).ne',inv_mul_cancel₀ (pos _).ne']
  have prod : D*D.adjugate=1:=by rw [mul_adjugate,show D.det=1 by simpa [D,det_diagonal] using volume,one_smul]
  calc D.adjugate=(E*D)*D.adjugate := by rw [inv,one_mul]
       _=E := by rw [Matrix.mul_assoc,prod,mul_one]

/-- The right metric of the inverse placement is diagonalized in the original
spatial principal axes with the reciprocal eigenvalues in their original order. -/
theorem pole_inverse_gram_labels {d : V} (pos : ∀ i,0<d i) (f : BasedFrame d) :
    pullMetric (inverseCoord f.chart) =ᶠ[𝓝 f.point] fun z=>BlockStress.conjugate (f.axes z) (diagonal (fun i=>(d i)⁻¹)) := by
  filter_upwards [inverse_gram_strain_germ f.chart f.inc.1,f.frame] with z eq frame
  rw [eq,frame.2.2.1,BlockStress.adjugate_conj _ _ frame.2.1,pole_adjugate_diagonal pos (based_pressure_volume f)]

/-- The inverse metric in a rotated source chart pulls back by orthogonal
conjugation at every differentiability point. -/
theorem pole_pull_metric_rotor (F : V→V) (U : Mat) (x : V) (df : DifferentiableAt ℝ F (U.mulVec x)) :
    pullMetric (F ∘ U.mulVec) x=U.transpose*pullMetric F (U.mulVec x)*U := by
  have lin:=(Cartesian.linear U).differentiableAt (x:=x)
  unfold pullMetric
  rw [chartJac_eq (df.comp x lin),chartJac_eq df,jac_comp _ _ _ df lin,jac_linear,transpose_mul]
  simp only [Matrix.mul_assoc]

/-- A developed chart reading a rotated inverse germ reads the dyad of the rotated
original spatial director under the same reciprocal label. -/
theorem pole_rotated_inverse_dyad {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (a : BasedFrame (fun i=>(d i)⁻¹)) (U : Mat) (ort : U.transpose*U=1)
    (mark : U.mulVec a.chart.base.coords=f.point)
    (eq : placed a.chart =ᶠ[𝓝 a.chart.base.coords] inverseCoord f.chart ∘ U.mulVec) (j : Fin 3) :
    materialProjectorStress (fun i=>(d i)⁻¹) (placed a.chart) j =ᶠ[𝓝 a.chart.base.coords]
      Tilt.tensor (rotorField U (principalColumn f.axes j)) (rotorField U (principalColumn f.axes j)) := by
  have ct : Tendsto U.mulVec (𝓝 a.chart.base.coords) (𝓝 f.point) := mark ▸ (Cartesian.linear U).continuous.continuousAt.tendsto
  have target:=f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)
  have gram:=pole_inverse_gram_labels pos f
  have diff : ∀ᶠ y in 𝓝 f.point,DifferentiableAt ℝ (inverseCoord f.chart) y:=by
    filter_upwards [target] with y hy
    exact (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds hy)).differentiableAt (by simp)
  filter_upwards [(material_projector_force_germ (fun i=>(d i)⁻¹) j eq).1,ct.eventually gram,ct.eventually f.frame,ct.eventually diff] with y same val frame df
  rw [same,materialProjectorStress,pole_pull_metric_rotor _ _ _ df,val]
  let Q:=U.transpose*f.axes (U.mulVec y)
  have qo : Q.transpose*Q=1:=by simp only [Q,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ←Matrix.mul_assoc U U.transpose,mul_eq_one_comm.mp ort,one_mul,frame.2.1]
  have conj (M : Mat) : U.transpose*BlockStress.conjugate (f.axes (U.mulVec y)) M*U=BlockStress.conjugate Q M:=by
    simp [Q,BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]
  rw [conj,spectral_filter _ (fun _ _ h=>inj (inv_injective h)) Q qo]
  ext i k
  have col (n : Fin 3) : rotorField U (principalColumn f.axes j) y n=Q n j:=by
    simp [rotorField,principalColumn_apply,Q,mul_apply,mulVec,dotProduct]
  simp [BlockStress.conjugate,mul_apply,diagonal_apply,basisVector,Tilt.tensor,col]

/-- The unit-shell correspondence gives a germ equality between the based reciprocal
placement and the original inverse, in the spin-adapted Cartesian ruler. -/
theorem pole_unit_inverse_placement {d : V} {D Y : Generator 1} {U : Mat} (ort : U.transpose*U=1)
    {S : C(shellStrip,realizedSphereInverses d D Y)} (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    {c q w} (g : DevelopedPolarFamily (fun i=>(d i)⁻¹) c q U w (ambientInverseStrip S))
    (z : shellStrip) (f : BasedFrame d) (rep : realizesSphereInverse D Y (S z).val f) :
    let a:=g.frame (poleUnitLabel z)
    U.mulVec a.chart.base.coords=f.point ∧ placed a.chart =ᶠ[𝓝 a.chart.base.coords] inverseCoord f.chart ∘ U.mulVec := by
  intro a
  have mk : U.mulVec a.chart.base.coords=(S z).val.base.val:=by
    change U.mulVec (g.frame _).chart.base.coords=_
    rw [g.mark,pole_unit_position U ort];exact congrArg Subtype.val (track z).symm
  obtain ⟨k,graph,place⟩:=pole_unit_development g z
  have ag : placed k.chart =ᶠ[𝓝 (S z).val.base.val] inverseCoord f.chart:=Germ.coe_eq.mp (graph.2.symm.trans rep.2.1)
  refine ⟨mk.trans rep.1.symm,?_⟩
  change placed (g.frame _).chart =ᶠ[_] _
  rw [place];exact ag.comp_tendsto (mk ▸ (Cartesian.linear U).continuous.continuousAt.tendsto)
end
end Ericksen.Plane.Dilation
