import Ericksen.AngularCapReturn

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm
local notation "𝕊" => {x : V // dot x x=1}

/-- Forget the sphere label while retaining the entire Cartesian analytic germ at that point. -/
def sphereAmbientReading : C(AmbientGerm (Subtype.val : 𝕊 → V),AmbientGerm (id : V → V)) := by
  let read (g : AmbientGerm (Subtype.val : 𝕊 → V)) : AmbientGerm (id : V → V):=⟨g.base.val,g.value,g.analytic⟩
  refine ⟨read,continuous_generateFrom_iff.mpr ?_⟩
  rintro _ ⟨F,U,op,rfl⟩
  exact graph_open F (op.preimage continuous_subtype_val)

/-- The same developed inverse section viewed in the full Cartesian germ space. -/
def ambientInverseStrip {d : V} {D Y : Generator 1} (S : C(shellStrip,realizedSphereInverses d D Y)) :
    C(shellStrip,AmbientGerm (id : V → V)) := ⟨fun z=>sphereAmbientReading (S z).val,sphereAmbientReading.continuous.comp (continuous_subtype_val.comp S.continuous)⟩

/-- Every chart reading on the connected strip carries the force slopes of its initial germ. -/
theorem inverse_strip_slopes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {D Y : Generator 1}
    (S : C(shellStrip,realizedSphereInverses d D Y)) (b z : shellStrip) (f : BasedFrame d)
    (h : realizesSphereInverse D Y (S z).val f) : materialSlopePair f D Y=inverseSphereSlopes (S b) := by
  have conn : IsPreconnected shellStrip:=((convex_Ioo (0:ℝ) Real.pi).prod (convex_univ : Convex ℝ (univ : Set ℝ))).isPreconnected
  letI : PreconnectedSpace shellStrip:=Subtype.preconnectedSpace conn
  have eq:=(inverse_sphere_slopes_local pos inj D Y).apply_eq_of_isPreconnected (isPreconnected_range S.continuous)
    (mem_range_self z) (mem_range_self b)
  exact ((sphere_inverse_slope_neighborhood pos inj f h).self_of_nhds _ (S z).property.choose_spec).symm.trans eq

/-- The inverse on the sphere becomes a forward placement at the reciprocal spectrum
with the two slopes interchanged. Its actual material position is read locally by every chart. -/
theorem inverse_strip_reciprocal_data {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {D Y : Generator 1}
    (center : Y.field 0=0) (U : Mat) (ort : U.transpose*U=1)
    (S : C(shellStrip,realizedSphereInverses d D Y)) (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    (b : shellStrip) (f : BasedFrame d) (initial : realizesSphereInverse D Y (S b).val f) :
    ∃ h : BasedFrame (fun i=>(d i)⁻¹),h.chart=reciprocalChart f.chart ∧
      let c:=poleSeedBand h Y D 0 center
      (∀ z,((ambientInverseStrip S) z).base=materialShellMark 0 U 1 z ∧
        materialRealizedGerm (fun i=>(d i)⁻¹) c ((ambientInverseStrip S) z)) ∧
      ∀ z (F : V → V),(ambientInverseStrip S) z∈graph F univ →
        (fun v=>materialReading (S v)) =ᶠ[𝓝 z] F ∘ materialShellMark 0 U 1 := by
  obtain ⟨h,ch,_,_,_,swap,_⟩:=reciprocal_physical_seed pos inj f D Y initial.2.2
  refine ⟨h,ch,?_,?_⟩
  · intro z
    obtain ⟨g,rep⟩:=(S z).property
    obtain ⟨k,ck,m,_,_,sl,law⟩:=reciprocal_physical_seed pos inj g D Y rep.2.2
    have fw : placed k.chart=inverseCoord g.chart:=by rw [ck];rfl
    have slopes : materialSlopePair g D Y=materialSlopePair f D Y:=
      (inverse_strip_slopes pos inj S b z g rep).trans (inverse_strip_slopes pos inj S b b f initial).symm
    refine ⟨congrArg Subtype.val (track z),placed k.chart,⟨k,m.trans rep.1,EventuallyEq.rfl,?_,?_⟩,?_⟩
    · exact sl.trans ((congrArg Prod.swap slopes).trans swap.symm)
    · change ∀ᶠ y in 𝓝 (S z).val.base.val,_
      rwa [←rep.1,←m]
    · rw [fw];exact rep.2.1
  · intro z F hz
    have mem : (S z).val∈graph F univ:=⟨mem_univ _,hz.2⟩
    filter_upwards [(continuous_subtype_val.comp S.continuous).continuousAt.eventually ((graph_open _ isOpen_univ).mem_nhds mem)] with v hv
    exact (material_reading_graph (S v) F hv.2).trans (congrArg F (congrArg Subtype.val (track v)))
end
end Ericksen.Plane.Dilation
