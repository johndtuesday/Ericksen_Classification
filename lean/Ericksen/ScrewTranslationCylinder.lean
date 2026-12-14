import Ericksen.MaterialTranslationDevelopment
import Ericksen.PhysicalRotationQuotient
import Ericksen.CylinderSignedAxisReading

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Compatibility Matrix

/-- Subtracting a multiple of a matched translation preserves the matching
equation and leaves the two spins fixed. -/
theorem subtract_matched_translation {d : V} (f : BasedFrame d) (s t : Generator 0) (a b : V)
    (push : forwardMatch f s t) (trans : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x a=b)
    (μ : ℝ) : forwardMatch f (KillingData.generator (s.spin,s.translation-μ • a))
      (KillingData.generator (t.spin,t.translation-μ • b)) := by
  filter_upwards [push,trans] with x hx ht
  have field (g : Generator 0) (v z : V) :
      (KillingData.generator (g.spin,g.translation-μ • v)).field z=g.field z-μ • v := by
    rw [KillingData.generator_field,←Generator.data_field g]
    change crossProduct g.spin z+(g.translation-μ • v)=(crossProduct g.spin z+g.translation)-μ • v
    abel
  rw [field,field,map_sub,map_smul,hx,ht]

/-- A matched translation transverse to the pure rotation's velocity supplies
a second independent direction in the measured zero-rate kernel. -/
theorem rotation_kernel_of_matched_translation {d : V} (m : RotationMark d) (a b : V)
    (trans : ∀ᶠ x in 𝓝 m.frame.chart.base.coords,fderiv ℝ (placed m.frame.chart) x a=b)
    (transverse : dot m.source.spin a≠0) : hasSecondDirection m := by
  let A := KillingData.generator (0,a)
  let B := KillingData.generator (0,b)
  have field (v z : V) : (KillingData.generator (0,v)).field z=v := by
    simp [KillingData.generator_field,KillingData.field]
  have pm : forwardMatch m.frame A B := by simpa only [forwardMatch,A,B,field] using trans
  let f := m.frame
  let u := chartMeridianVelocity f m.target f.point
  let w := chartMeridianVelocity f B f.point
  let e := (radiusRulers f 1 0).2.2.1
  have su : m.source.field f.chart.base.coords=∑ i,u i • e i :=
    chart_velocity_material_value f _ _ 1 one_pos m.positive m.simple m.motionMatch
  have sw : a=∑ i,w i • e i := by
    simpa only [A,field] using chart_velocity_material_value f A B 1 one_pos m.positive m.simple pm
  have perp : dotProduct m.source.spin (m.source.field f.chart.base.coords)=0 := by
    rw [←Generator.data_field,KillingData.field]
    change dotProduct m.source.spin (crossProduct m.source.spin _+m.source.translation)=0
    rw [dotProduct_add,dot_self_cross,zero_add]; exact m.sourcePure
  refine ⟨u,w,?_,?_,actual_orbit_kill_velocity f _ _ m.positive m.simple m.motionMatch,
    actual_orbit_kill_velocity f _ _ m.positive m.simple pm⟩
  · intro eq
    exact m.sourceOff (by simpa only [eq,Pi.zero_apply,zero_smul,Finset.sum_const_zero] using su)
  · intro α eq
    have dep : a=α • m.source.field f.chart.base.coords := by
      rw [su,sw,eq,Finset.smul_sum]
      simp only [Pi.smul_apply,smul_smul,smul_eq_mul]
    exact transverse (by rw [dep]; exact (dotProduct_smul _ _ _).trans (by rw [perp,smul_zero]))

/-- On the specified physical chart, one genuine angular match and any
matched translation with nonzero source spin projection force an F5
cylinder. No pressure, pitch or dimension condition is required. -/
theorem cylinder_of_transverse_translation {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0) (a b : V)
    (push : forwardMatch f s t)
    (trans : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x a=b)
    (transverse : dot s.spin a≠0) : Nonempty (MarkedCylinder f.chart) := by
  let μ := dot s.spin s.translation / dot s.spin a
  let p := KillingData.generator (s.spin,s.translation-μ • a)
  let q := KillingData.generator (t.spin,t.translation-μ • b)
  have ps : p.spin=s.spin := killingData_spin _
  have pp : forwardMatch f p q := subtract_matched_translation f s t a b push trans μ
  have ns : p.spin≠0 := by
    intro h
    apply transverse
    simp [←ps,h,dot]
  have pure : dot p.spin p.translation=0 := by
    rw [ps]
    change dotProduct s.spin (s.translation-μ • a)=0
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ transverse).symm
  obtain ⟨moveP,moveQ⟩ := matched_angular_marks_move f pos inj p q ns pp
  let m : RotationMark d := ⟨f,p,q,pos,inj,ns,(matched_spin_zero_iff f pos inj p q pp).not.mp ns,
    pure,(matched_angular_pure_iff f pos inj p q ns pp).mp pure,moveP,moveQ,pp⟩
  by_cases slope : measuredSlope m
  · exact cylinder_from_measured_pair m slope
      (rotation_kernel_of_matched_translation m a b trans (by simpa only [m,ps] using transverse))
  · exact local_zero_pressure_cylinder m slope

/-- Every marked cylinder at simple spectrum matches the specified source
spin as a constant translation, in its original Cartesian chart. -/
theorem cylinder_translates_matched_spin {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    (m : MarkedCylinder f.chart) (s t : Generator 0) (push : forwardMatch f s t) :
    ∃ b : V, ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x s.spin=b := by
  obtain ⟨β,hs⟩ := centered_spin_on_cylinder_axis m.g s
    (marked_cylinder_centers_fields m s t (simple_cylinder_nonaffine_parameters f m inj) push).1
  have ax := marked_cylinder_axial_match m
  change ∀ᶠ x in 𝓝 f.chart.base.coords,_ at ax
  refine ⟨β • (m.E • m.h.Q.mulVec (basisVector 2)),ax.mono fun x h => ?_⟩
  rw [hs,map_smul]
  exact congrArg (β • ·) (by simpa [cylinderAxialPair,KillingData.field] using h)

/-- For a matched angular physical germ, F5 agreement near its original
base is equivalent to first-order material strain stationarity along its
original Cartesian spin. -/
theorem cylinder_iff_material_spin_stationary {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0)
    (ns : s.spin≠0) (push : forwardMatch f s t) :
    Nonempty (MarkedCylinder f.chart) ↔ materialMetricStationary f.chart s.spin := by
  constructor
  · rintro ⟨m⟩
    exact (material_stationary_iff_translation f pos inj _).mpr (cylinder_translates_matched_spin f inj m s t push)
  · intro h
    obtain ⟨b,tr⟩ := (material_stationary_iff_translation f pos inj _).mp h
    exact cylinder_of_transverse_translation f pos inj s t _ b push tr
      (fun e => ns (dotProduct_self_eq_zero.mp e))

end
end Ericksen.Plane.CylinderModes
