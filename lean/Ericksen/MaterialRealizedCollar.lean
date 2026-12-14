import Ericksen.MaterialBallEquilibrium

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Every point of the developed material ball has an actual universally
incompressible chart at the original ordered spectrum, whose forward
placement is the developed function and whose base is the prescribed point. -/
theorem material_ball_frame_at {d r} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (P : MaterialPlacementBall f r) (pr : 0<r) {y} (hy : y∈ball f.chart.base.coords r) :
    ∃ h : BasedFrame d,h.chart.base.coords=y ∧ h.point=P.forward y ∧ placed h.chart=P.forward := by
  obtain ⟨c,mk,src,sub,inv,volume,der,_⟩:=chart_of_analytic_inverse isOpen_ball P.forward P.analytic P.volume hy
  let δ:=fun i=>(d i)⁻¹
  have base:=c.mapsTo _ c.hasBase
  have law (z) (hz : z∈c.target) : spatialB c z=inverseStrain P.forward z:=by
    change gradient c.place (inverseCoord c z)*(gradient c.place (inverseCoord c z)).transpose=_
    rw [inv,der _ hz];rfl
  have spec : ∀ᶠ z in 𝓝 (c.place c.base).coords,∃ A : Mat,A.transpose*A=1 ∧ spatialB c z=BlockStress.conjugate A (diagonal δ):=by
    filter_upwards [c.openTarget.mem_nhds base] with z hz
    obtain ⟨_,ort,form⟩:=material_ball_spectrum P pr (sub hz)
    have JJ:=mul_eq_one_comm.mp (chart_forward_inverse_matrix c hz)
    rw [inv] at JJ
    obtain ⟨A,ok,eq⟩:=inverse_gradient_spectrum pos JJ ort form
    exact ⟨A,ok,by change jac (placed c) (inverseCoord c z)*(jac (placed c) (inverseCoord c z)).transpose=_;rw [inv];exact eq⟩
  have pair:=spec.mono fun z ⟨A,ort,form⟩=>show tracePair (spatialB c z)=tracePair (diagonal δ) by rw [form,BlockStress.pair_conj _ _ ort]
  have st : spatialB c =ᶠ[𝓝 (c.place c.base).coords] inverseStrain P.forward:=Filter.mem_of_superset (c.openTarget.mem_nhds base) law
  obtain ⟨a,b,pa,pb⟩:=material_ball_pressures pos P pr (sub base)
  have inc:=incompressible_of_fixed_pair_pressures c ⟨c.source,c.openSource,c.hasBase,Subset.rfl,volume⟩ pair
    (pressure_of_stress_germ st pa) (pressure_of_stress_germ (st.mono fun _ e=>congrArg Matrix.adjugate e) pb)
  have pd (i) : 0<δ i:=inv_pos.mpr (pos i)
  obtain ⟨g,hg⟩:=basedFrame_of_chart c inc δ (fun _ _ e=>inj (inv_injective e)) spec
  have rc:=reciprocal_equilibrium g pd
  have gr:=reciprocal_spectral_germ g pd
  obtain ⟨h,rh⟩:=basedFrame_of_chart (reciprocalChart g.chart) rc d inj (by simpa only [δ,inv_inv] using gr)
  rw [hg] at rh
  have fwd : placed h.chart=P.forward:=by rw [rh];exact inv
  have atY : h.chart.base.coords=y:=by rw [rh];exact mk
  exact ⟨h,atY,by change placed h.chart h.chart.base.coords=_;rw [fwd,atY],fwd⟩

/-- A whole open material collar obtained from coherent closed-curve centers
carries actual original-spectrum frames at every point. Each frame has the
glued forward germ and matches both proper generators on a neighborhood. -/
theorem material_realized_collar {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand) :
    ∃ r>0,∀ (C U : Set V) (f : C → BasedFrame d) (old : V → V),
    (∀ a,(f a).chart.base.coords=a.val ∧ materialCircleMember c (f a) ∧ placed (f a).chart =ᶠ[𝓝 a.val] old) →
    IsOpen U → ∀ π : V → V,ContinuousOn π U → MapsTo π U C → (∀ y∈U,y∈ball (π y) r) →
    ∃ F : V → V,AnalyticOnNhd ℝ F U ∧ (∀ y∈U,π y=y → F =ᶠ[𝓝 y] old) ∧
      ∀ y∈U,(jac F y).det=1 ∧ ∃ h : BasedFrame d,h.chart.base.coords=y ∧ h.point=F y ∧
        placed h.chart =ᶠ[𝓝 y] F ∧ ∀ᶠ x in 𝓝 y,fderiv ℝ (placed h.chart) x (c.material.field x)=c.spatial.field (placed h.chart x) := by
  obtain ⟨r,pr,ext⟩:=material_circle_collar pos inj c
  refine ⟨r,pr,?_⟩;intro C U f old seed op π cont maps tube
  obtain ⟨F,an,roots,loc⟩:=ext C U f old seed op π cont maps tube
  refine ⟨F,an,roots,?_⟩;intro y hy
  obtain ⟨vol,_,g,P,memb,mem,same⟩:=loc y hy
  obtain ⟨h,mark,point,placement⟩:=material_ball_frame_at pos inj P pr mem
  obtain ⟨_,_,_,mark₀,_,_⟩:=memb
  have law:=material_ball_match P pr _ _ mark₀.matched
  exact ⟨vol,h,mark,point.trans same.self_of_nhds.symm,placement ▸ same.symm,
    placement ▸ Filter.mem_of_superset (isOpen_ball.mem_nhds mem) law⟩

end
end Ericksen.Plane.Dilation
