import Ericksen.ProperCartesianCovector

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The Cartesian reciprocal is invariant on a joint neighborhood of
base position and finite proper flow time if the map intertwines the
two physical generators as a germ. -/
theorem proper_cartesian_transport (D Y : Generator 1) (p q : V) (dp : D.field p=0) (yq : Y.field q=0)
    (F : V → V) (x : V) (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ fderiv ℝ F y (D.field y)=Y.field (F y)) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0),properCartesianReciprocal F D Y (properRay D p z.1 z.2)=
      properCartesianReciprocal F D Y z.1 := by
  have near : Tendsto (fun z : V × ℝ=>properRay D p z.1 z.2) (𝓝 (x,0)) (𝓝 x):=by
    simpa only [(proper_ray_time D p x dp 0).1] using (proper_ray_joint_continuous D p).continuousAt (x:=(x,0)).tendsto
  filter_upwards [eventually_eventually_nhds.mpr (proper_flow_match D Y p q dp yq F x law),
    continuousAt_fst.tendsto.eventually law,near.eventually law] with z germ dz dy
  have fixed : Tendsto (fun v : V=>(v,z.2)) (𝓝 z.1) (𝓝 z):=continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have mat:=proper_jacobian_transport D Y p q z.2 F z.1 (fixed.eventually germ) dz.1 dy.1
  rw [proper_reciprocal_matrix _ _ _ _ dy.1,proper_reciprocal_matrix _ _ _ _ dz.1,germ.self_of_nhds,
    proper_ray_velocity D p _ dp,proper_ray_velocity Y q _ yq,proper_relative_time_transform _ _ _ _ _ _ _ _ mat,
    proper_weight_invariant _ _ _ (Real.exp_ne_zero _) ]

/-- Actual orbit-time readings on a section's two tangent columns and
its velocity column are the section connection and one. -/
theorem proper_time_on_axes (s : OrbitSection) (x : P) (nz : s.speed x≠0) :
    (s.axes x).transpose.mulVec (properTimeVector (s.velocity x))=![s.connection x 0,s.connection x 1,1] := by
  unfold properTimeVector
  rw [mulVec_smul]
  have coord (i : Fin 3) : (s.axes x).transpose.mulVec (s.velocity x) i=dot (s.velocity x) ((s.axes x).transpose i):=by
    change dot _ _=dot _ _;simp [dot,mul_comm]
  funext i;fin_cases i
  · change (s.speed x)⁻¹*((s.axes x).transpose.mulVec (s.velocity x) 0)=_
    rw [coord];change _=s.mixed 0 x/s.speed x;rw [div_eq_inv_mul];rfl
  · change (s.speed x)⁻¹*((s.axes x).transpose.mulVec (s.velocity x) 1)=_
    rw [coord];change _=s.mixed 1 x/s.speed x;rw [div_eq_inv_mul];rfl
  · change (s.speed x)⁻¹*((s.axes x).transpose.mulVec (s.velocity x) 2)=1
    rw [coord];exact inv_mul_cancel₀ nz

/-- When the actual derivative carries all three section columns, the
Euclidean norm of the Cartesian relative time form equals the dual
horizontal metric norm of the measured connection difference. -/
theorem proper_section_dual (t s : OrbitSection) (J : Mat) (x : P)
    (cols : J*t.axes x=s.axes x) (dt : t.density x≠0) (ss : s.speed x≠0) :
    dot (properRelativeTime J (t.velocity x) (s.velocity x)) (properRelativeTime J (t.velocity x) (s.velocity x))=
      quad (inverseForm (t.metric x)) (t.connection x-s.connection x) := by
  obtain ⟨st,mt⟩:=proper_denominators dt
  apply horizontal_dual_square (t.axes x) _ (t.speed x) (t.connection x)
  · exact (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr ((axes_det ..).trans_ne dt))
  · exact axes_gram t x st
  · exact mt
  · rw [properRelativeTime,mulVec_sub,mulVec_mulVec,←transpose_mul,cols,
      proper_time_on_axes _ _ st,proper_time_on_axes _ _ ss]
    funext i;fin_cases i <;> simp

/-- The Cartesian reciprocal on the restored target section equals its
two-dimensional reading at any regular matched point, without flow-time
or compactness assumptions. -/
theorem proper_section_reciprocal (t s : OrbitSection) (D Y : Generator 1) (F : V → V) (x : P)
    (df : DifferentiableAt ℝ F (physicalPoint t x)) (agree : F (physicalPoint t x)=physicalPoint s x)
    (cols : chartJac F (physicalPoint t x)*(properOrbitReading D t x).axes x=(properOrbitReading Y s x).axes x)
    (nd : (properOrbitReading D t x).density x≠0) (ns : (properOrbitReading Y s x).speed x≠0) :
    let T:=properOrbitReading D t x;let S:=properOrbitReading Y s x
    properCartesianReciprocal F D Y (physicalPoint t x)=reciprocalSpeedNorm (T.speed x) (T.metric x)
      (T.connection x-S.connection x) := by
  dsimp only
  have tv : (properOrbitReading D t x).velocity x=D.field (physicalPoint t x):=proper_reading_velocity ..
  have su : (properOrbitReading Y s x).velocity x=Y.field (physicalPoint s x):=proper_reading_velocity ..
  rw [proper_reciprocal_matrix _ _ _ _ df,agree,←tv,←su,
    proper_section_dual _ _ _ _ cols nd ns];rfl

end
end Ericksen.Plane.Dilation
