import Ericksen.PolarPhysicalSections

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Unscaled horizontal log-polar section coordinates. -/
def polePlanarOffset (x : P) : V :=sliceMap (planar 1 0 x)

/-- The log-polar section coordinates are analytic on the full angular plane. -/
theorem pole_planar_offset_analytic (x : P) : AnalyticAt ℝ polePlanarOffset x := by
  have eq : polePlanarOffset=tubeLogPosition ∘ sliceMap:=by
    funext y;ext i;fin_cases i <;> simp [polePlanarOffset,tubeLogPosition,cyl,sliceMap,planar]
  rw [eq];exact (pole_log_position_analytic _).comp (sliceMap.analyticAt _)

/-- The actual rescaled target section is analytic at each lifted point,
using the reciprocal physical frame at that point. -/
theorem pole_paired_slice_analytic {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (a : V→BasedFrame (fun i=>(d i)⁻¹))
    (ha : ∀ x,(a x).chart=reciprocalChart (g.frame x).chart ∧ (a x).point=tubeLogPosition x)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (o : V) (x : P) :
    AnalyticAt ℝ (polePairedSlice g δ h k o).position x := by
  let z:=poleZoomLabel δ h k (sliceMap x)
  have reg:=inverse_analytic_at_mark (isolated_both_rulers (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq))).1
    (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq)) (a z)
  rw [(ha z).1,(ha z).2,←pole_source_restores pd h k x] at reg
  have F : AnalyticAt ℝ (placed (g.frame z).chart) (physicalPoint (poleSourceSection δ h) x):=reg
  have B : AnalyticAt ℝ (physicalPoint (poleSourceSection δ h)) x:=
    (analyticAt_const (v:=(![0,0,h]:V))).add (((δ • ContinuousLinearMap.id ℝ V).analyticAt _).comp (pole_planar_offset_analytic x))
  have im : AnalyticAt ℝ (poleImageSection (poleSourceSection δ h) (placed (g.frame z).chart) o).position x:=
    ((δ⁻¹ • ContinuousLinearMap.id ℝ V).analyticAt _).comp ((F.comp B).sub (analyticAt_const (v:=o)))
  exact im.congr (pole_paired_slice_germ g pd h k o x).symm

/-- In displacement units the centered target is exactly the inverse
placement coordinate of the reciprocal ruler germ at the slice center. -/
theorem pole_paired_ruler_germ {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (a : V→BasedFrame (fun i=>(d i)⁻¹))
    (ha : ∀ x,(a x).chart=reciprocalChart (g.frame x).chart ∧ (a x).point=tubeLogPosition x)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (p : P) :
    let z:=poleZoomLabel δ h k (sliceMap p)
    (polePairedSlice g δ h k (polePlacedSlice g δ h k p)).position =ᶠ[𝓝 p]
      fun y=>inverseProjection (radiusRulers (a z) δ (polePlanarOffset y-polePlanarOffset p)) := by
  intro z
  have inv : inverseCoord (a z).chart=placed (g.frame z).chart:=by rw [(ha z).1];rfl
  have mk : (a z).point=physicalPoint (poleSourceSection δ h) p:=(ha z).2.trans (pole_source_restores pd h k p).symm
  have pt : (a z).point=(g.frame z).chart.base.coords:=(ha z).2.trans (g.mark z).symm
  have step (y) : (a z).point+δ • (polePlanarOffset y-polePlanarOffset p)=physicalPoint (poleSourceSection δ h) y:=by
    rw [mk,smul_sub]
    change (![0,0,h]+δ • polePlanarOffset p)+(_-_)=![0,0,h]+δ • polePlanarOffset y
    abel
  filter_upwards [pole_placed_slice_germ g pd h k p] with y hy
  change δ⁻¹ • (polePlacedSlice g δ h k y-polePlacedSlice g δ h k p)=δ⁻¹ •
    (inverseCoord (a z).chart ((a z).point+δ • (polePlanarOffset y-polePlanarOffset p))-inverseCoord (a z).chart (a z).point)
  rw [step,inv,pt,hy];rfl

end
end Ericksen.Plane.Dilation
