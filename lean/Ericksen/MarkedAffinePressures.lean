import Ericksen.SpecifiedPressurePair

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The incompressibility law and the frame's measured strain at its own
mark give a unit product of the three fixed eigenvalues. -/
theorem based_pressure_volume {d : V} (f : BasedFrame d) : ∏ i,d i=1 := by
  obtain ⟨N,_,mem,_,volume⟩:=f.inc.1
  have jac : (gradient f.chart.place f.chart.base.coords).det=1:=volume _ mem
  have src : (f.chart.inverse ⟨f.point⟩).coords=f.chart.base.coords:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have sp : (spatialB f.chart f.point).det=1:=by simp [spatialB,src,det_mul,jac]
  have fr:=f.frame.self_of_nhds
  have spec : spatialB f.chart f.point=BlockStress.conjugate (f.axes f.point) (diagonal d):=fr.2.2.1
  rw [spec] at sp
  simpa [BlockStress.conjugate,det_mul,det_diagonal,show (f.axes f.point).det=1 from fr.1] using sp

/-- Simple positive spectrum forces both affine pressure constants on any
regular open set satisfying the two spherical compatibility equations. -/
theorem rank_open_affine_pressures (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (vol : ∏ i,d i=1) (S U : ℝ) (W : Set (ℝ × ℝ)) (op : IsOpen W) (ne : W.Nonempty)
    (reg : W⊆regularRankValues (diagonal d).trace (diagonal d).adjugate.trace)
    (eq : ∀ z∈W,sphereRankCompatibility (diagonal d).trace (diagonal d).adjugate.trace S U z.1 z.2) :
    S=2*(diagonal d).trace ∧ U=2*(diagonal d).adjugate.trace := by
  have coef:=rank_coefficient_extraction _ _ S U W op ne reg eq
  exact affine_pressure_of_coefficient_tests d pos inj vol S U coef.1 coef.2

/-- On the original germ of matched pure dilations, a rank-two ray forces
the common Poisson constants to take their affine values. Each angular
neighborhood realizes the corresponding longitudinal and signed transverse
speed derivatives on a nonempty open subimage. -/
theorem matched_rank_affine_pressures {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (nk : k≠0) (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x)) :
    ∃ p q S U,D.field p=0 ∧ J.field q=0 ∧ realizedPressurePair f p q S U ∧
      (∀ᶠ y in 𝓝 f.point,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → y=q+r • E 0 →
        sphereRadiusLaplacian (inverseCoord f.chart) q p r E+6*radiusRatio (inverseCoord f.chart) q p r E 0 0=U) ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        let T:=pullMetric (placed f.chart);let G:=sphereGram T p r E
        let L:=(diagonal d).trace;let K:=(diagonal d).adjugate.trace
        0<angularCovector G 0 → angularCovector G 1=0 → gradientSpeedRate (circleGram T p r E 1)≠0 →
        S=2*L ∧ U=2*K ∧ ∀ V₀∈𝓝 (0 : ℝ × ℝ),∃ W : Set (ℝ × ℝ),IsOpen W ∧ W.Nonempty ∧ W⊆regularRankValues L K ∧
          ∀ w∈W,∃ z∈V₀,angularRankMap T p r E z=w ∧
            ∃ B : Mat,B.transpose*B=1 ∧ B 0=rankChartFrame E z 0 ∧ rankCoordinates T p r B=w ∧
            gradientSpeedRate (circleGram T p r B 0)=2*L-4*w.1-2*w.1*transverseShape L K w.1 w.2 ∧
            gradientSpeedRate (circleGram T p r B 1)=2*w.1*signedAngularShear (sphereGram T p r B) := by
  obtain ⟨p,q,S,U,dp,jq,target,all⟩:=matched_pure_dilation_system_B f nk D J sd sj push
  obtain ⟨p',q',d',j',eu⟩:=pure_dilation_euler_germ f nk D J sd sj push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk
  obtain ⟨_,_,uj,_⟩:=J.unique_center nk
  have pe:p'=p:=(ud _ d').trans (ud _ dp).symm
  have qe:q'=q:=(uj _ j').trans (uj _ jq).symm
  subst p';subst q'
  have germ:=open_image_for_pressure_pair f p q S U eu all
  refine ⟨p,q,S,U,dp,jq,all,target,?_⟩
  filter_upwards [germ] with x hx
  intro r hr E ort pt
  dsimp only
  intro grad zero transverse
  have patch:=hx r hr E ort pt grad zero transverse
  obtain ⟨W,o,ne,g,vals⟩:=patch _ Filter.univ_mem
  obtain ⟨hS,hU⟩:=rank_open_affine_pressures d pos inj (based_pressure_volume f) S U W o ne g (fun z hz=>(vals z hz).1)
  refine ⟨hS,hU,?_⟩
  intro V₀ mem
  obtain ⟨W,o,ne,g,vals⟩:=patch V₀ mem
  refine ⟨W,o,ne,g,?_⟩
  intro w hw
  obtain ⟨z,hz,co,realized⟩:=(vals w hw).2
  rw [hS,hU] at realized
  have sam : rankCoordinates _ p r (rankChartFrame E z)=w:=co
  have data:=physical_affine_pressure_rates _ p r (rankChartFrame E z) _ _ (sam ▸ g hw) realized
  dsimp only at data
  rw [sam] at data
  exact ⟨z,hz,co,data⟩

end
end Ericksen.Plane.Dilation
