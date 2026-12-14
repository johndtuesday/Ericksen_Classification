import Ericksen.BoundedRulerData
import Ericksen.IsochoricInverseChart
import Ericksen.TangentEigenframe

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- Spatial strain written using the derivative of the unit-volume inverse placement. -/
def inverseStrain (F : V → V) (y : V) : Mat :=
  let A := (jac F y).adjugate
  A*A.transpose

/-- On the actual germ, local volume preservation gives the inverse determinant and
identifies the adjugate expression for the physical strain. -/
theorem inverse_strain_germ (c : Chart) (iso : isochoric c) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords), (jac (inverseCoord c) y).det=1 ∧
      inverseStrain (inverseCoord c) y=spatialB c y := by
  let o := placed c c.base.coords
  let ψ := inverseCoord c
  have ht : o∈c.target := c.mapsTo _ c.hasBase
  obtain ⟨P,op,b,_,volume⟩ := iso
  have dinv (z) (hz : z∈c.target) : DifferentiableAt ℝ ψ z :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)).differentiableAt (by simp)
  have base : ψ o=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have back : Tendsto ψ (𝓝 o) (𝓝 c.base.coords) := base ▸ (dinv _ ht).continuousAt.tendsto
  filter_upwards [c.openTarget.mem_nhds ht,back.eventually (op.mem_nhds b)] with y hy hp
  have forward := (c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo _ hy))).differentiableAt (by simp)
  have inv := jac_mul_of_inverse_germ (placed c) ψ forward (dinv y hy)
    (Filter.mem_of_superset (c.openTarget.mem_nhds hy) (fun z hz => congrArg Current.coords (c.rightInv z hz)))
  have vol : (jac (placed c) (ψ y)).det=1 := volume _ hp
  have ji : (jac ψ y).det=1 := by simpa [Matrix.det_mul,vol] using congrArg Matrix.det inv
  refine ⟨ji,?_⟩
  change (jac ψ y).adjugate * (jac ψ y).adjugate.transpose = jac (placed c) (ψ y) * (jac (placed c) (ψ y)).transpose
  rw [forward_eq_adjugate inv ji]

/-- The Jacobian determinant of a real analytic inverse is analytic in physical coordinates. -/
theorem analytic_jac_det {F : V → V} {y : V} (a : AnalyticAt ℝ F y) :
    AnalyticAt ℝ (fun z => (jac F z).det) y := by
  apply det_analytic_of_entries; intro i j
  have e : AnalyticAt ℝ (fun z => fderiv ℝ F z (basisVector j)) y :=
    ((ContinuousLinearMap.apply ℝ V (basisVector j : V)).analyticAt _).comp a.fderiv
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) i).analyticAt _).comp e

/-- Analytic inverse placement and signed principal axes continuing their actual marked
germs on the physical target ball. The full-ball unit determinant is included. -/
structure InverseFramePatch {d} (g : BasedFrame d) (r : ℝ) where
  inverse : V → V
  axes : V → Mat
  analytic : AnalyticOnNhd ℝ inverse (ball g.point r)
  axes_analytic : ∀ i j, AnalyticOnNhd ℝ (fun y => axes y i j) (ball g.point r)
  agrees : inverse =ᶠ[𝓝 g.point] inverseCoord g.chart
  axes_agree : axes =ᶠ[𝓝 g.point] g.axes
  volume : ∀ y∈ball g.point r,(jac inverse y).det=1

/-- A single physical radius develops both the inverse placement and its measured
signed axes for every marked frame in the bounded bracket band. -/
theorem uniform_inverse_frame_patch (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (M : ℝ) (hm : 0≤M) :
    ∃ r>0, ∀ g : BasedFrame d, ‖brackets g.state‖≤M → Nonempty (InverseFramePatch g r) := by
  obtain ⟨r,pr,ext⟩ := bounded_analytic_readings d iso pos inj hm
  refine ⟨r,pr,?_⟩; intro g hb
  obtain ⟨X,an,eq⟩ := ext g hb
  let ψ := inverseCoord g.chart
  let F (y : V) := ψ g.point + inverseProjection (X (y-g.point))
  have a : AnalyticOnNhd ℝ F (ball g.point r) := by
    intro y hy
    have mem : y-g.point∈ball (0:V) r := by simpa [mem_ball,dist_eq_norm] using hy
    exact analyticAt_const.add ((inverseProjection.analyticAt _).comp ((an _ mem).comp (f := fun z : V => z-g.point) (analyticAt_id.sub analyticAt_const)))
  have back : Tendsto (fun y : V => y-g.point) (𝓝 g.point) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).continuousAt (x := g.point) |>.tendsto (f := fun y : V => y-g.point)
  have agree : F =ᶠ[𝓝 g.point] ψ := by
    filter_upwards [back.eventually eq] with y ey
    change ψ g.point+inverseProjection (X (y-g.point))=ψ y
    rw [ey]; change ψ g.point+(1:ℝ)⁻¹ • (ψ (g.point+(1:ℝ) • (y-g.point))-ψ g.point)=ψ y
    simp only [inv_one,one_smul]; rw [show g.point+(y-g.point)=y by abel]; abel
  let U (y : V) := stateAxes d (X (y-g.point))
  have au (i j : Fin 3) : AnalyticOnNhd ℝ (fun y => U y i j) (ball g.point r) := by
    intro y hy
    have mem : y-g.point∈ball (0:V) r := by simpa [mem_ball,dist_eq_norm] using hy
    exact (state_axes_analytic d i j _ trivial).comp (f := fun z => X (z-g.point))
      ((an _ mem).comp (f := fun z : V => z-g.point) (analyticAt_id.sub analyticAt_const))
  have ug : U =ᶠ[𝓝 g.point] g.axes := by
    filter_upwards [back.eventually eq] with y ey
    change stateAxes d (X (y-g.point))=g.axes y
    rw [ey]; ext i j
    change g.axes (g.point+(1:ℝ) • (y-g.point)) i j * Real.sqrt (d j) / Real.sqrt (d j)=_
    rw [one_smul,show g.point+(y-g.point)=y by abel,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (pos j)).ne']
  refine ⟨⟨F,U,a,au,agree,ug,?_⟩⟩
  have localVol : (fun y => (jac F y).det) =ᶠ[𝓝 g.point] (fun _ => 1) := by
    filter_upwards [agree.fderiv (𝕜 := ℝ),inverse_strain_germ g.chart g.inc.1] with y ey data
    have je : jac F y=jac ψ y := congrArg (fun L : V →L[ℝ] V => fun i j => L (basisVector j) i) ey
    rw [je]; exact data.1
  exact (show AnalyticOnNhd ℝ (fun y => (jac F y).det) _ from fun y h => analytic_jac_det (a y h)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self pr) localVol

/-- A common physical target radius for analytic inverse developments of all bounded
frames at a fixed positive simple spectrum with isolated brackets. The actual inverse
germ, including its based value, is preserved and the Jacobian is one throughout. -/
theorem uniform_analytic_inverse_ball (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (M : ℝ) (hm : 0≤M) :
    ∃ r>0, ∀ g : BasedFrame d, ‖brackets g.state‖≤M → ∃ F : V → V,
      AnalyticOnNhd ℝ F (ball g.point r) ∧ F =ᶠ[𝓝 g.point] inverseCoord g.chart ∧
      ∀ y∈ball g.point r,(jac F y).det=1 := by
  obtain ⟨r,pr,h⟩ := uniform_inverse_frame_patch d iso pos inj M hm
  refine ⟨r,pr,?_⟩; intro g hb
  obtain ⟨p⟩ := h g hb
  exact ⟨p.inverse,p.analytic,p.agrees,p.volume⟩

end
end Ericksen.Plane
