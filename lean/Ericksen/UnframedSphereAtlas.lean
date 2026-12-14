import Ericksen.SpherePhysicalSheet
import Ericksen.MatchedAngularAlternatives

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A physical chart realizing the marked sphere trace, specified using its
incompressibility and pointwise spectral data. Local diagonalizers need not
be chosen consistently, even inside this chart. -/
def unframedSphereChartAt (d : V) (D Y : Generator 1) (G : V → Mat) (x : V) (c : Chart) : Prop :=
  placed c c.base.coords=x ∧ incompressible c ∧
  (∀ᶠ y in 𝓝 x,∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal d)) ∧
  (∀ᶠ y in 𝓝 c.base.coords,fderiv ℝ (placed c) y (D.field y)=Y.field (placed c y)) ∧
  ∀ᶠ y in 𝓝 x,dot y y=1 → G y=pullMetric (inverseCoord c) y

/-- Recover an actual smooth signed based frame in the given chart
from its germ of pointwise diagonalizations at simple spectrum. -/
theorem unframed_chart_realizes_trace {d : V} (inj : Function.Injective d) (D Y : Generator 1)
    (G : V → Mat) (x : V) (c : Chart) (h : unframedSphereChartAt d D Y G x c) :
    ∃ f : BasedFrame d,f.chart=c ∧ f.point=x ∧ physicalSphereTraceAt f D Y G := by
  rcases h with ⟨rfl,inc,spec,push,tr⟩
  obtain ⟨f,eq⟩:=basedFrame_of_chart c inc d inj spec
  have pt : f.point=placed c c.base.coords:=by rw [BasedFrame.point,eq];rfl
  refine ⟨f,eq,pt,?_,?_⟩
  · simpa only [eq] using push
  · simpa only [eq,pt] using tr

/-- Full regular-sphere exclusion from actual charts, with no prescribed
principal frames or separate isolation input. One fixed label works for all
realizing based frames at the fixed positive simple spectrum. -/
theorem unframed_physical_sphere_exclusion {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (center : Y.field 0=0) (G : V → Mat)
    (atlas : ∀ x,dot x x=1 → ∃ c : Chart,unframedSphereChartAt d D Y G x c) :
    ∃ i : Fin 3,∀ f : BasedFrame d,dot f.point f.point=1 → physicalSphereTraceAt f D Y G →
      principalTwist f.axes i f.point=0 := by
  apply physical_sphere_trace_exclusion (isolated_both_rulers pos inj).1 pos inj D Y center G
  intro x hx
  obtain ⟨c,h⟩:=atlas x hx
  obtain ⟨f,_,pt,tr⟩:=unframed_chart_realizes_trace inj D Y G x c h
  exact ⟨f,pt,tr⟩

/-- At a fully twisting physical mark, no common relative inverse-metric
trace extending that germ admits such unframed charts on the entire sphere. -/
theorem twisting_mark_excludes_unframed_atlas {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (center : Y.field 0=0) (f : BasedFrame d) (hx : dot f.point f.point=1)
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ¬ ∃ G : V → Mat,physicalSphereTraceAt f D Y G ∧
      ∀ x,dot x x=1 → ∃ c : Chart,unframedSphereChartAt d D Y G x c := by
  rintro ⟨G,tr,atlas⟩
  obtain ⟨i,zero⟩:=unframed_physical_sphere_exclusion pos inj D Y center G atlas
  exact twist i (zero f hx tr)
end
end Ericksen.Plane.Dilation
