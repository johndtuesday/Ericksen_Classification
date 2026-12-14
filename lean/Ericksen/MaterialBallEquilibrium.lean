import Ericksen.MaterialCircleCollar
import Ericksen.InversePatchEquilibrium

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The signed spatial axes, read as functions of material position, diagonalize
the actual forward strain everywhere on the developed ball with the original
ordered spectrum. -/
theorem material_ball_spectrum {d r} {f : BasedFrame d} (P : MaterialPlacementBall f r) (pr : 0<r)
    {x} (hx : x∈ball f.chart.base.coords r) :
    (P.axes x).det=1 ∧ (P.axes x).transpose*P.axes x=1 ∧
    jac P.forward x*(jac P.forward x).transpose=BlockStress.conjugate (P.axes x) (diagonal d) := by
  let o:=f.chart.base.coords;let U:=ball o r
  have pass {G H : V → ℝ} (a : AnalyticOnNhd ℝ G U) (b : AnalyticOnNhd ℝ H U) (eq : G =ᶠ[𝓝 o] H):=
    a.eqOn_of_preconnected_of_eventuallyEq b (convex_ball _ _).isPreconnected (mem_ball_self pr) eq hx
  have ct : Tendsto (placed f.chart) (𝓝 o) (𝓝 f.point):=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.tendsto
  have near : ∀ᶠ z in 𝓝 o,(P.axes z).det=1 ∧ (P.axes z).transpose*P.axes z=1 ∧
      jac P.forward z*(jac P.forward z).transpose=BlockStress.conjugate (P.axes z) (diagonal d):=by
    filter_upwards [ct.eventually f.frame,P.axes_agree,P.agrees.fderiv (𝕜:=ℝ),f.chart.openSource.mem_nhds f.chart.hasBase] with z frame eq der mem
    have back:=congrArg Material.coords (f.chart.leftInv _ mem)
    change inverseCoord f.chart (placed f.chart z)=z at back
    change P.axes z=f.axes (placed f.chart z) at eq
    rw [eq];refine ⟨frame.1,frame.2.1,?_⟩
    have law:=frame.2.2.1
    change jac (placed f.chart) (inverseCoord f.chart (placed f.chart z))*(jac (placed f.chart) (inverseCoord f.chart (placed f.chart z))).transpose=_ at law
    rw [back] at law
    rw [show jac P.forward z=jac (placed f.chart) z from congrArg (fun L : V →L[ℝ] V=>fun i j=>L (basisVector j) i) der]
    exact law
  have j i k z (hz : z∈U) : AnalyticAt ℝ (fun y=>jac P.forward y i k) z:=by
    exact ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp (((ContinuousLinearMap.apply ℝ V (basisVector k : V)).analyticAt _).comp (P.analytic z hz).fderiv)
  refine ⟨pass (fun z hz=>det_analytic_of_entries (fun i j=>P.axes_analytic i j z hz)) analyticOnNhd_const (near.mono fun _ h=>h.1),?_,?_⟩
  · ext i k
    exact pass (G:=fun z=>((P.axes z).transpose*P.axes z) i k) (H:=fun _=>(1:Mat) i k) (fun z hz=>Finset.univ.analyticAt_sum fun l _=>(P.axes_analytic l i z hz).mul (P.axes_analytic l k z hz))
      analyticOnNhd_const (near.mono fun _ h=>congrFun (congrFun h.2.1 i) k)
  · ext i k
    apply pass (G:=fun z=>(jac P.forward z*(jac P.forward z).transpose) i k)
      (H:=fun z=>BlockStress.conjugate (P.axes z) (diagonal d) i k)
    · exact fun z hz=>Finset.univ.analyticAt_sum fun l _=>(j i l z hz).mul (j k l z hz)
    · intro z hz
      simp only [BlockStress.conjugate,mul_apply,transpose_apply]
      exact Finset.univ.analyticAt_sum fun l _=>(Finset.univ.analyticAt_sum fun v _=>(P.axes_analytic i v z hz).mul analyticAt_const).mul (P.axes_analytic k l z hz)
    · exact near.mono fun _ h=>congrFun (congrFun h.2.2 i) k

/-- In reciprocal ruler order the two linear trial stresses have local
pressure witnesses at every point of the actual material ball. -/
theorem material_ball_pressures {d r} {f : BasedFrame d} (pos : ∀ i,0<d i)
    (P : MaterialPlacementBall f r) (pr : 0<r) {x} (hx : x∈ball f.chart.base.coords r) :
    ∃ p q,pressureBalances (inverseStrain P.forward) p x ∧
      pressureBalances (fun y=>(inverseStrain P.forward y).adjugate) q x := by
  let c:=reciprocalChart f.chart
  have inc:=reciprocal_equilibrium f pos
  have mk:= (reciprocal_mark_volume f.chart f.inc.1).1
  obtain ⟨a,b,pa,pb⟩:=Spectrum.linear_pressures c inc
  change placed c c.base.coords=f.chart.base.coords at mk
  rw [show (c.place c.base).coords=f.chart.base.coords from mk] at pa pb
  have eq : inverseStrain P.forward =ᶠ[𝓝 f.chart.base.coords] spatialB c := by
    have e:=inverse_strain_germ c inc.1
    rw [mk] at e
    filter_upwards [e,P.agrees.fderiv (𝕜:=ℝ)] with z h j
    have col : jac P.forward z=jac (inverseCoord c) z:=congrArg (fun L : V →L[ℝ] V=>fun i j=>L (basisVector j) i) j
    exact (congrArg (fun A : Mat=>A.adjugate*A.adjugate.transpose) col).trans h.2
  obtain ⟨u,hu⟩:=continue_stress_pressure isOpen_ball (convex_ball _ _).isPreconnected
    (fun i j y hy=>(inverse_stress_analytic (P.analytic y hy) i j).1) (mem_ball_self pr) (pressure_of_stress_germ eq pa) hx
  obtain ⟨v,hv⟩:=continue_stress_pressure isOpen_ball (convex_ball _ _).isPreconnected
    (fun i j y hy=>(inverse_stress_analytic (P.analytic y hy) i j).2) (mem_ball_self pr)
    (pressure_of_stress_germ (eq.mono fun _ h=>congrArg Matrix.adjugate h) pb) hx
  exact ⟨u,v,hu,hv⟩

end
end Ericksen.Plane.Dilation
