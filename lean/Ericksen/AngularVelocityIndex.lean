import Ericksen.SphereChartSaddleIndex

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
local notation "D" => Fin 2 → ℝ
local notation "C" => ContinuousLinearEquiv.finTwoArrow ℝ ℝ

/-- Positive continuous periodic rescaling preserves the lifted index of an actual loop. -/
theorem circle_index_positive_scale {γ : ℝ → ℂ} {k : ℤ} (index : hasCircleIndex γ k)
    (a : ℝ → ℝ) (ca : Continuous a) (turn : Function.Periodic a (2*Real.pi)) (pos : ∀ t,0<a t) :
    hasCircleIndex (fun t=>(a t:ℂ)*γ t) k := by
  obtain ⟨cg,pg,nz,A,cA,polar,increment⟩:=index
  refine ⟨(Complex.continuous_ofReal.comp ca).mul cg,fun t=>by simp only [turn t,pg t],
    fun t=>mul_ne_zero (Complex.ofReal_ne_zero.mpr (pos t).ne') (nz t),A,cA,?_,increment⟩
  intro t
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos t),circleMap_zero,Complex.ofReal_mul,
    mul_assoc,←circleMap_zero,polar]

/-- Dividing the angular area flux by the sine restores the angular velocity
of V on the regular chart. -/
theorem director_angular_velocity_push (e : V → V) (Y : Generator 1) (U : Mat) (ω : ℝ)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (z : ℝ×ℝ) (nonpole : Real.sin z.1≠0) :
    let S:=regularShellMark 0 U
    fderiv ℝ S z ((Real.sin z.1)⁻¹ • angularQuotientFlux e 0 U ω z)=directorSphereField Y e (S z) := by
  intro S;rw [map_smul,director_angular_push e Y U ω center ort det spin z,smul_smul,
    inv_mul_cancel₀ nonpole,one_smul]

/-- On a positive-sine chart the isolated-zero and index conclusions for an
area flux pass to the actual angular velocity on all sufficiently small circles.
No global sign assumption about the sine of colatitude is needed. -/
theorem chart_flux_remove_density (J : ℝ×ℝ → ℝ×ℝ) (z : ℝ×ℝ) (chart : 0<Real.sin z.1)
    (k : ℤ) :
    let p:=(C).symm z;let F:=planarComplexField (chartFluxField J) p
    let G:=planarComplexField (chartFluxField (fun w=>(Real.sin w.1)⁻¹ • J w)) p
    (∃ R : ℝ,0<R ∧ (∀ v : ℂ,‖v‖<R → (F v=0 ↔ v=0)) ∧
      ∀ r : ℝ,0<r → r<R → hasCircleIndex (fun t=>F (circleMap 0 r t)) k) →
    ∃ R : ℝ,0<R ∧ (∀ v : ℂ,‖v‖<R → (G v=0 ↔ v=0)) ∧
      ∀ r : ℝ,0<r → r<R → hasCircleIndex (fun t=>G (circleMap 0 r t)) k := by
  intro p F G initial
  obtain ⟨R,pr,isol,index⟩:=initial
  let a:=fun v : ℂ=>Real.sin ((C) (planarComplexCoord.symm v+p)).1
  have ca : Continuous a:=Real.continuous_sin.comp (continuous_fst.comp
    ((C).continuous.comp (planarComplexCoord.symm.continuous.add continuous_const)))
  have base : a 0=Real.sin z.1:=by simp [a,p]
  have near:=ca.continuousAt (x:=0) |>.eventually (lt_mem_nhds (base.symm ▸ chart))
  obtain ⟨S,ps,ball⟩:=Metric.mem_nhds_iff.mp near
  have scale (v : ℂ) : G v=(((a v)⁻¹:ℝ):ℂ)*F v:=by
    simp only [G,F,planarComplexField,chartFluxField,map_smul,Complex.real_smul,a]
  refine ⟨min R S,lt_min pr ps,fun v hv=>?_,fun r hr small=>?_⟩
  · have pos : 0<a v:=ball (Metric.mem_ball.mpr (by simpa using (lt_min_iff.mp hv).2))
    rw [scale,mul_eq_zero,or_iff_right (Complex.ofReal_ne_zero.mpr (inv_ne_zero pos.ne')),isol _ (lt_min_iff.mp hv).1]
  · let g:=fun t=>a (circleMap 0 r t)
    have cg : Continuous g:=ca.comp (continuous_circleMap 0 r)
    have pg t : 0<g t:=by
      apply ball;simpa [Metric.mem_ball,abs_of_pos hr] using (lt_min_iff.mp small).2
    have period : Function.Periodic g (2*Real.pi):=fun t=>congrArg a (periodic_circleMap 0 r t)
    have h:=circle_index_positive_scale (index r hr (lt_min_iff.mp small).1)
      (fun t=>(g t)⁻¹) (cg.inv₀ fun t=>(pg t).ne') (fun t=>congrArg Inv.inv (period t)) (fun t=>inv_pos.mpr (pg t))
    simpa only [scale,g] using h

end
end Ericksen.Plane.Dilation
