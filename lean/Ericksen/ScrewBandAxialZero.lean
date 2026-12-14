import Ericksen.PhysicalScrewSector

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Height-independence on one physical circle of labels propagates by radial
ODE uniqueness to the whole positive meridian. No limit at infinity is needed. -/
theorem based_height_independent_of_slice {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {a : ℝ} (pa : 0<a)
    (slice : ∀ j,z j a=z 0 a) : ∀ r,0<r → ∀ j,z j r=z 0 r := by
  let R := screwStateField d (dot s.spin s.spin) 0
  have reg : ContDiff ℝ 1 R := contDiff_iff_contDiffAt.mpr fun v=>(screw_state_field_analytic d _ 0 v).contDiffAt
  intro r pr j
  have curve (i : ℝ) := log_radial_band_curve (z i) R (fun u pu=>(based_band_derivatives band pos inj pu i).1) pa
  have equal := complete_curves_agree R reg _ _ (curve j) (curve 0) (by simpa using slice j)
  simpa only [Real.exp_log (div_pos pr pa),show a*(r/a)=r by field_simp] using congrFun equal (Real.log (r/a))

/-- One zero of the actual axial vector field at a finite positive radius
is equivalent to independence of all 22 entries from height at every radius. -/
theorem based_height_independent_iff_axial_zero {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    (∀ r,0<r → ∀ j,z j r=z 0 r) ↔ ∃ a : ℝ,0<a ∧ ∃ j : ℝ,screwStateField d (dot s.spin s.spin) 1 (z j a)=0 := by
  let Z := screwStateField d (dot s.spin s.spin) 1
  constructor
  · intro all
    have h := (based_band_derivatives band pos inj zero_lt_one 0).2
    have eq : (fun j=>z j 1)=fun _=>z 0 1 := funext (all 1 zero_lt_one)
    rw [eq] at h
    exact ⟨1,zero_lt_one,0,by simpa using h.unique (hasDerivAt_const (0:ℝ) (z 0 1))⟩
  · rintro ⟨a,pa,j,zero⟩
    let R := fun u=>a⁻¹ • Z u
    have reg : ContDiff ℝ 1 R := contDiff_const.smul (contDiff_iff_contDiffAt.mpr fun v=>(screw_state_field_analytic d _ 1 v).contDiffAt)
    have curve (u : ℝ) : HasDerivAt (fun v=>z (j+v) a) (R (z (j+u) a)) u := by
      simpa only [Function.comp_def,one_mul,mul_one,one_smul] using
        ((based_band_derivatives band pos inj pa (j+u)).2.scomp u ((hasDerivAt_id' u).const_add j))
    have eq := complete_curves_agree R reg _ (fun _=>z j a) curve
      (fun v=>by simpa [R,Z,zero] using hasDerivAt_const v (z j a)) (by simp)
    have const (v : ℝ) : z v a=z j a := by simpa using congrFun eq (v-j)
    exact based_height_independent_of_slice band pos inj pa (fun v=>(const v).trans (const 0).symm)

/-- On the original chart, one finite physical axial zero forces an actual
marked cylinder. The full polar strain law and its six Cartesian derivatives
are evaluated at the based material mark, including its actual radius. -/
theorem based_cylinder_of_axial_zero {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    (m : PhysicalMeridian s c f.chart.base.coords) (push : forwardMatch f s t) {z}
    (band : basedScrewBand f s t m z)
    (zero : ∃ a : ℝ,0<a ∧ ∃ j : ℝ,screwStateField d (dot s.spin s.spin) 1 (z j a)=0) :
    Nonempty (MarkedCylinder f.chart) := by
  let y : P := ![m.radius,0]
  let p : V := ![m.radius,0,0]
  let w := Real.sqrt (dot s.spin s.spin)
  let g := screwPolarPose ss axis m
  have atMark : f.chart.base.coords=m.atCoord (y 0) (y 1) := by simpa [y,PhysicalMeridian.atCoord] using m.based
  have base : g.act (F3.source p)=f.chart.base.coords := (screw_pose_section ss axis m m.radius 0).trans atMark.symm
  have all := (based_height_independent_iff_axial_zero band pos inj).mpr zero
  have read := measured_screw_sector_strain f pos inj s t ss push axis m y m.positive atMark band.1
  have cut : m.radius/2<m.radius := by linarith [m.positive]
  have tail (r : ℝ) (hr : m.radius/2≤r) := all r (lt_of_lt_of_le (half_pos m.positive) hr)
  have six := pitched_readback_six_entries tail f.chart g p m.positive cut base w
    (fun u=>(screwMeridianLabel w (screwSignedPitch s) u) 1)
    (fun _ θ x=>BlockStress.conjugate (g.Q*F3.rotation θ) (screwTensorReading d (dot s.spin s.spin) 1 x)) read
  rw [←(screw_pose_spin ss axis m).2] at six
  obtain ⟨b,tr⟩ := (material_stationary_iff_translation f pos inj s.spin).mp ((material_stationary_iff_six_entries _ _).mpr six)
  exact cylinder_of_transverse_translation f pos inj s t s.spin b push tr (fun e=>ss (dotProduct_self_eq_zero.mp e))

end
end Ericksen.Plane.CylinderModes
