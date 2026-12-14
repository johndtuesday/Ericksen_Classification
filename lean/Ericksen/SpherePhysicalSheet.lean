import Ericksen.RegularSpherePhysicalTrace
import Mathlib.Topology.Covering

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A physical realization on a sheet over the sphere. The local inverse
Gram is read at the projected point; equality is required only along the
sheet, and the chosen deformation is matched on its actual open chart. -/
def physicalSphereSheetAt {M : Type*} [TopologicalSpace M] {d : V}
    (q : M → {x : V // dot x x=1}) (T : M → Mat) (D Y : Generator 1) (a : M) (f : BasedFrame d) : Prop :=
  f.point=(q a).1 ∧
  (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) ∧
  ∀ᶠ b in 𝓝 a,T b=pullMetric (inverseCoord f.chart) (q b).1

/-- A continuous section of the marked sheet turns its local physical
realizations into a single relative inverse-metric trace on the sphere. -/
theorem section_descends_physical_trace {M : Type*} [TopologicalSpace M] {d : V}
    (q : M → {x : V // dot x x=1}) (T : M → Mat) (D Y : Generator 1)
    (s : {x : V // dot x x=1} → M) (cs : Continuous s) (right : Function.RightInverse s q) :
    ∃ G : V → Mat,∀ (u : {x : V // dot x x=1}) (f : BasedFrame d),
      physicalSphereSheetAt q T D Y (s u) f → physicalSphereTraceAt f D Y G := by
  classical
  let G (x : V) := if h : dot x x=1 then T (s ⟨x,h⟩) else 0
  refine ⟨G,fun u f h=>⟨h.2.1,?_⟩⟩
  have pt : f.point=u.1:=h.1.trans (congrArg Subtype.val (right u))
  have sub : ∀ᶠ v : {x : V // dot x x=1} in 𝓝 u,G v.1=pullMetric (inverseCoord f.chart) v.1:=by
    filter_upwards [cs.continuousAt.eventually h.2.2] with v hv
    simpa only [G,dif_pos v.2,right v] using hv
  rw [pt]
  exact eventually_nhdsWithin_iff.mp ((eventually_nhds_subtype_iff {x : V | dot x x=1} u
    (fun y=>G y=pullMetric (inverseCoord f.chart) y)).mp sub)

/-- On any sheet admitting a continuous section, physical coverage along
that section forces one common zero-twist label in every realizing chart
along it. The full sheet need not be injective. -/
theorem section_physical_twist_exclusion {M : Type*} [TopologicalSpace M] {d : V}
    (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (q : M → {x : V // dot x x=1}) (T : M → Mat) (D Y : Generator 1) (center : Y.field 0=0)
    (s : {x : V // dot x x=1} → M) (cs : Continuous s) (right : Function.RightInverse s q)
    (cover : ∀ u,∃ f : BasedFrame d,physicalSphereSheetAt q T D Y (s u) f) :
    ∃ i : Fin 3,∀ u,∀ f : BasedFrame d,physicalSphereSheetAt q T D Y (s u) f →
      principalTwist f.axes i f.point=0 := by
  obtain ⟨G,desc⟩:=section_descends_physical_trace (d:=d) q T D Y s cs right
  have pt (u) (f : BasedFrame d) (h : physicalSphereSheetAt q T D Y (s u) f) : f.point=u.1:=
    h.1.trans (congrArg Subtype.val (right u))
  have atlas (x : V) (hx : dot x x=1) : ∃ g : BasedFrame d,g.point=x ∧ physicalSphereTraceAt g D Y G := by
    let u : {x : V // dot x x=1}:=⟨x,hx⟩
    obtain ⟨f,h⟩:=cover u
    exact ⟨f,pt u f h,desc u f h⟩
  obtain ⟨i,van⟩:=physical_sphere_trace_exclusion iso pos inj D Y center G atlas
  exact ⟨i,fun u f h=>van f (by rw [pt u f h];exact u.2) (desc u f h)⟩
end
end Ericksen.Plane.Dilation
