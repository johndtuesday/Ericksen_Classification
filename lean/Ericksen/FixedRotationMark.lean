import Ericksen.VaryingRotationLimits

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Cartesian Compatibility

/-- A witness for the actual twenty-entry set with both squared spins and
both pressure readings prescribed. The two rotation axes can vary. -/
structure FixedRotationMark (d : V) (G H k l : ℝ) where
  frame : BasedFrame d
  material : Generator 0
  spatial : Generator 0
  radius : ℝ
  positive : 0<radius
  material_nonzero : material.spin≠0
  spatial_nonzero : spatial.spin≠0
  material_norm : dot material.spin material.spin=G
  spatial_norm : dot spatial.spin spatial.spin=H
  material_pure : dot material.spin material.translation=0
  spatial_pure : dot spatial.spin spatial.translation=0
  matched : forwardMatch frame material spatial
  measured : speedSq material frame.chart.base.coords=radius^2*G
  forward : forceSlope (placed frame.chart) material frame.chart.base.coords=k
  reverse : forceSlope (inverseCoord frame.chart) spatial frame.point=l

def fixedMarkState {d G H k l} (w : FixedRotationMark d G H k l) := normMark w.frame w.spatial w.radius

theorem fixed_mark_range (d : V) (G H k l : ℝ) :
    actualLocus d G H k l=range (fixedMarkState (d:=d) (G:=G) (H:=H) (k:=k) (l:=l)) := by
  ext x; constructor
  · rintro ⟨f,s,t,r,h,ns,nt,sm,tm,sp,tp,p,rd,fs,is,m⟩
    exact ⟨⟨f,s,t,r,h,ns,nt,sm,tm,sp,tp,p,rd,fs,is⟩,m.symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w.frame,w.material,w.spatial,w.radius,w.positive,w.material_nonzero,w.spatial_nonzero,
      w.material_norm,w.spatial_norm,w.material_pure,w.spatial_pure,w.matched,w.measured,w.forward,w.reverse,rfl⟩

/-- A vector of coefficients expanded in the indicated Cartesian ruler. -/
def rulerValue (u : V) (A : Fin 3 → V) := ∑ i,u i • A i

theorem ruler_value_continuous : Continuous (fun p : V × (Fin 3 → V) => rulerValue p.1 p.2) := by
  unfold rulerValue; fun_prop

/-- Both translated and rescaled velocities are read from the very same
three normalized entries, in the two different physical rulers. -/
theorem fixed_mark_translations {d G H k l} (w : FixedRotationMark d G H k l)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    let X := radiusRulers w.frame w.radius 0
    let u := fun i => fixedMarkState w (.inr i)
    (radiusGenerator w.material w.frame.chart.base.coords w.radius).translation=rulerValue u X.2.2.1 ∧
    (radiusGenerator w.spatial w.frame.point w.radius).translation=rulerValue u X.2.1 := by
  intro X u
  let v := chartMeridianVelocity w.frame w.spatial w.frame.point
  have vel := chart_velocity_material_value w.frame w.material w.spatial w.radius w.positive pos inj w.matched
  have scale (A : Fin 3 → V) : w.radius⁻¹ • (∑ i,v i • A i)=rulerValue u A := by
    simp only [rulerValue,Finset.smul_sum,smul_smul,u,fixedMarkState,normMark,Sum.elim_inr,div_eq_inv_mul,v]
  exact ⟨(congrArg (w.radius⁻¹ • ·) vel).trans (scale _),
    (congrArg (w.radius⁻¹ • ·) (paired_mark_columns _ _ _ _ _ w.matched.self_of_nhds vel)).trans (scale _)⟩

/-- The normalized material translation has exactly the prescribed squared speed. -/
theorem fixed_mark_unit_speed {d G H k l} (w : FixedRotationMark d G H k l) :
    let v := (radiusGenerator w.material w.frame.chart.base.coords w.radius).translation
    dot v v=G := by
  intro v
  change dotProduct (w.radius⁻¹ • _) (w.radius⁻¹ • _)=G
  rw [smul_dotProduct,dotProduct_smul]
  change w.radius⁻¹*(w.radius⁻¹*speedSq _ _)=G
  rw [w.measured]; field_simp [w.positive.ne']; ring

/-- The normalized spatial coefficients are exactly the target ruler coordinates. -/
theorem fixed_mark_coords {d G H k l} (w : FixedRotationMark d G H k l) :
    (fun i => fixedMarkState w (.inr i))=rulerCoords d (radiusRulers w.frame w.radius 0).2.1
      (radiusGenerator w.spatial w.frame.point w.radius).translation := by
  ext i
  simp [fixedMarkState,normMark,chartMeridianVelocity,rulerCoords,radiusRulers,chartReading,radiusGenerator,
    Finset.mul_sum,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

end
end Ericksen.Plane.CylinderModes
