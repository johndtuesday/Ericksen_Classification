import Ericksen.MaterialEndpointControl
import Ericksen.UniformOffAxisMarks

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes ScrewExterior AmbientGerm
open scoped unitInterval
local notation "𝕊" => {x : V // dot x x=1}

/-- Both pressure slopes persist for every representative near a given
realized inverse germ. Reversing the chart interchanges the two slopes. -/
theorem sphere_inverse_slope_neighborhood {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {D Y : Generator 1} {e : realizedSphereInverses d D Y} (f : BasedFrame d)
    (rep : realizesSphereInverse D Y e.val f) :
    ∀ᶠ b in 𝓝 e,∀ k : BasedFrame d,realizesSphereInverse D Y b.val k → materialSlopePair k D Y=materialSlopePair f D Y := by
  obtain ⟨g,ch,src,_,_,swap,push⟩:=reciprocal_physical_seed pos inj f D Y rep.2.2
  have near:=material_slope_neighborhood g Y D push
  rw [src,rep.1,ch] at near
  have proj : Continuous (fun b : realizedSphereInverses d D Y=>b.val.base.1):=
    continuous_subtype_val.comp (inverse_sphere_local_projection pos inj D Y).1.continuous
  have atE : e.val∈graph (inverseCoord f.chart) univ:=⟨mem_univ _,rep.2.1⟩
  filter_upwards [proj.continuousAt (x:=e) |>.eventually near,
    continuous_subtype_val.continuousAt (x:=e) |>.eventually ((graph_open _ isOpen_univ).mem_nhds atE)] with b hb graphB
  intro k hk
  obtain ⟨l,cl,srcL,_,_,sl,_⟩:=reciprocal_physical_seed pos inj k D Y hk.2.2
  have eq:=hb l (srcL.trans hk.1) (by rw [cl];exact Germ.coe_eq.mp (hk.2.1.symm.trans graphB.2))
  exact Prod.swap_injective (sl.symm.trans (eq.trans swap))

/-- The ordered force slopes are well defined on the physical inverse-germ space. -/
def inverseSphereSlopes {d : V} {D Y : Generator 1} (e : realizedSphereInverses d D Y) : ℝ × ℝ :=
  materialSlopePair e.property.choose D Y

/-- The physical slope reading is locally constant even if only a germ
of the inverse, including its ambient derivatives, is specified. -/
theorem inverse_sphere_slopes_local {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1) :
    IsLocallyConstant (inverseSphereSlopes (d:=d) (D:=D) (Y:=Y)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro e
  exact (sphere_inverse_slope_neighborhood pos inj e.property.choose e.property.choose_spec).mono
    fun b hb=>hb b.property.choose b.property.choose_spec

/-- A continuous preterminal lift fixes both pressure slopes from its
initial germ for all later times and all their actual representatives. -/
theorem preterminal_fixed_slopes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {D Y : Generator 1}
    (T : I) (L : I → realizedSphereInverses d D Y) (ct : ContinuousOn L (Iio T)) :
    ∀ t<T,∀ f : BasedFrame d,realizesSphereInverse D Y (L t).val f → materialSlopePair f D Y=inverseSphereSlopes (L 0) := by
  intro t ht f h
  let S:=Icc (0:I) t
  have conn : IsPreconnected S:=IsInducing.subtypeVal.isPreconnected_image.mp (by rw [image_subtype_val_Icc];exact isPreconnected_Icc)
  have ctS : ContinuousOn L S:=ct.mono (fun x hx=>lt_of_le_of_lt hx.2 ht)
  have lc:=inverse_sphere_slopes_local pos inj D Y
  have eq:=lc.apply_eq_of_isPreconnected (conn.image L ctS)
    (mem_image_of_mem L (right_mem_Icc.mpr (bot_le : (0:I)≤t))) (mem_image_of_mem L (left_mem_Icc.mpr (bot_le : (0:I)≤t)))
  exact ((sphere_inverse_slope_neighborhood pos inj f h).self_of_nhds _ (L t).property.choose_spec).symm.trans eq
end
end Ericksen.Plane.Dilation
