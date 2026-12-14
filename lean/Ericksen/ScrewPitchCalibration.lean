import Ericksen.ScrewTranslationCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Meridian

/-- In the cylinder pose of a centered angular field its squared pitch is
the squared signed axial drift, including for an orientation-reversing pose. -/
theorem centered_pitch_reading (g : Motion) (s : Generator 0) (ns : s.spin≠0)
    (c : cylinderCentered (cylinderPoseSpin g s) (cylinderPoseShift g s)) :
    pitchSquare s=(cylinderPoseShift g s 2)^2 := by
  let e := g.Q.mulVec (basisVector 2)
  let v := cylinderPoseShift g s
  obtain ⟨β,sp⟩ := centered_spin_on_cylinder_axis g s c
  change s.spin=β • e at sp
  have unit : dotProduct e e=1 := by
    dsimp [e]; rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,g.orthogonal,one_mulVec]
    simp [dotProduct,basisVector]
  have line : v=v 2 • basisVector 2 := by
    ext i; fin_cases i <;> simp [v,basisVector,c.2.2.1,c.2.2.2]
  have velocity : s.field g.offset=v 2 • e := by
    calc
      _ = g.Q.mulVec v := by
        change _=g.Q.mulVec (g.Q.transpose.mulVec _)
        rw [mulVec_mulVec,mul_eq_one_comm.mp g.orthogonal,one_mulVec]
      _ = _ := by conv_lhs => rw [line,mulVec_smul]
  have proj : dotProduct s.spin (s.field g.offset)=dotProduct s.spin s.translation := by
    rw [←Generator.data_field,KillingData.field]
    change dotProduct s.spin (crossProduct s.spin _+s.translation)=_
    rw [dotProduct_add,dot_self_cross,zero_add]
  have nβ : β≠0 := by intro h; exact ns (by simpa [h] using sp)
  change (dotProduct s.spin s.translation)^2/dotProduct s.spin s.spin=(v 2)^2
  rw [←proj,velocity,sp]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,unit,mul_one]
  field_simp [nβ]; ring

/-- The specified screw fields on the two rulers have signed axial drifts
related by the cylinder's own axial multiplier. -/
theorem cylinder_signed_pitch_transport {c : Chart} (m : MarkedCylinder c) (s t : Generator 0)
    (nonaff : m.K≠0 ∨ m.M^2≠1)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x)) :
    cylinderPoseShift m.h t 2=m.E*cylinderPoseShift m.g s 2 := by
  obtain ⟨cs,ct⟩ := marked_cylinder_centers_fields m s t nonaff push
  have e := (marked_cylinder_velocity_readings m s t push).self_of_nhds
  simp only [cylinder_reading_centered _ _ cs,cylinder_reading_centered _ _ ct] at e
  simpa [logShearBlock,mulVec,dotProduct,Fin.sum_univ_three] using (congrFun e 2).symm

/-- The same axial principal label governs both the squared pitches and
the two physical pressure slopes, including when both slopes vanish. -/
theorem screw_pitch_pressure_label {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ns : s.spin≠0) (push : forwardMatch f s t)
    (stationary : materialMetricStationary f.chart s.spin) :
    ∃ i : Fin 3,pitchSquare t=d i*pitchSquare s ∧
      forceSlope (inverseCoord f.chart) t f.point= -(d i*forceSlope (placed f.chart) s f.chart.base.coords) := by
  obtain ⟨m⟩ := (cylinder_iff_material_spin_stationary f pos inj s t ns push).mpr stationary
  obtain ⟨i,hi⟩ := marked_cylinder_axial_stretch f m
  have nonaff := simple_cylinder_nonaffine_parameters f m inj
  obtain ⟨cs,ct⟩ := marked_cylinder_centers_fields m s t nonaff push
  refine ⟨i,?_,by rw [hi]; exact marked_cylinder_slope_identity m f.inc.1 s t push⟩
  rw [hi,centered_pitch_reading m.g s ns cs,centered_pitch_reading m.h t
    ((matched_spin_zero_iff f pos inj s t push).not.mp ns) ct,cylinder_signed_pitch_transport m s t nonaff push,mul_pow]

end
end Ericksen.Plane.CylinderModes
