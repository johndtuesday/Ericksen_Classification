import Ericksen.InverseKillingFlux
import Ericksen.PosedCylinderGradient

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

private theorem current_differentiable (T : V → Mat) (s : Generator 0) {x : V}
    (reg : ∀ i j, DifferentiableAt ℝ (fun z => T z i j) x) :
    DifferentiableAt ℝ (killingFlux T s) x := by
  have ds : DifferentiableAt ℝ s.field x := by
    change DifferentiableAt ℝ (fun z : V => (0:ℝ) • z+s.rotation z+s.translation) x
    simp
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℝ (fun z => ∑ j,T z i j*s.field z j) x
  exact DifferentiableAt.sum fun j _ => (reg i j).mul (differentiableAt_pi.mp ds j)

/-- The inverse pressure slope at the placed mark is the divergence of
the adjugate Killing current at the material mark. Unit volume and the
matched differential germ suffice for this pointwise identity. -/
theorem inverse_slope_as_material_current (c : Chart) (iso : isochoric c) (s t : Generator 0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x)) :
    vectorDiv (killingFlux (fun x => (pullMetric (placed c) x).adjugate) s) c.base.coords =
      forceSlope (inverseCoord c) t (placed c c.base.coords) := by
  let x := c.base.coords
  let y := placed c x
  have f : ContDiffAt ℝ 2 (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  have u : ContDiffAt ℝ 2 (inverseCoord c) y :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (c.mapsTo _ c.hasBase))).of_le (by decide)
  have reg := pullMetric_diff (inverseCoord c) u
  have p := piola_divergence (v := killingFlux (pullMetric (inverseCoord c)) t) f (current_differentiable _ _ reg)
  have pull := inverse_killing_piola c iso s t push
  obtain ⟨N,_,mark,_,vol⟩ := iso
  have det : (chartJac (placed c) x).det=1 := by
    rw [chartJac_eq (f.differentiableAt (by norm_num))]
    exact vol x mark
  rw [vector_div_of_germ pull,det,one_mul] at p
  exact p.trans (killing_flux_div _ _ reg (Eventually.of_forall (pullMetric_symmetric _)))

/-- A constant symmetric material stress contributes zero divergence
to every Cartesian Killing current. -/
theorem fixed_stress_current_zero (D : Mat) (sym : D.transpose=D) (s : Generator 0) (x : V) :
    vectorDiv (killingFlux (fun _ => D) s) x=0 := by
  rw [killing_flux_div (fun _ => D) s (y := x) (fun i j => differentiableAt_const _) (Eventually.of_forall (fun _ i j =>
    (congrFun (congrFun sym j) i)))]
  simp [divergence,partialD,dot]

/-- If adj(C)+e C is a fixed symmetric material tensor as a germ,
the two specified matched Killing slopes satisfy l = -e k. -/
theorem matched_slopes_of_constant_pencil (c : Chart) (iso : isochoric c) (s t : Generator 0)
    (e : ℝ) (D : Mat) (sym : D.transpose=D)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x))
    (pencil : (fun x => (pullMetric (placed c) x).adjugate + e • pullMetric (placed c) x)
      =ᶠ[𝓝 c.base.coords] fun _ => D) :
    forceSlope (inverseCoord c) t (placed c c.base.coords) = -(e*forceSlope (placed c) s c.base.coords) := by
  let x := c.base.coords
  let C := pullMetric (placed c)
  let X := killingFlux C s
  let Y := killingFlux (fun _ => D) s
  have reg : ContDiffAt ℝ 2 (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  have dX : DifferentiableAt ℝ X x := current_differentiable _ _ (pullMetric_diff _ reg)
  have dY : DifferentiableAt ℝ Y x := current_differentiable _ _ (fun _ _ => differentiableAt_const _)
  have germ : killingFlux (fun z => (C z).adjugate) s =ᶠ[𝓝 x] fun z => Y z - e • X z := by
    filter_upwards [pencil] with z h
    change (C z).adjugate + e • C z = D at h
    change (C z).adjugate.mulVec (s.field z) = D.mulVec _ - e • (C z).mulVec _
    simp [←h,Matrix.add_mulVec,Matrix.smul_mulVec_assoc]
  have div : vectorDiv (fun z => Y z-e • X z) x = vectorDiv Y x-e*vectorDiv X x := by
    let dx := differentiableAt_pi.mp dX
    let dy := differentiableAt_pi.mp dY
    change (∑ i,fderiv ℝ (fun z => Y z i - e * X z i) x (basisVector i)) = _ - _
    simp only [fderiv_sub (dy _) ((differentiableAt_const e).mul (dx _)),fderiv_const_mul (dx _),
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
    rfl
  rw [←inverse_slope_as_material_current c iso s t push,vector_div_of_germ germ,div,
    show vectorDiv Y x=0 from fixed_stress_current_zero D sym s x,zero_sub]
  rw [show vectorDiv X x = forceSlope (placed c) s x from killing_flux_div _ _ (pullMetric_diff _ reg)
    (Eventually.of_forall (pullMetric_symmetric _))]

/-- Every matched Killing pair on the same physical marked cylinder
obeys the axial slope identity, with no assumption on the direction of
either generator in the coordinate presentation. -/
theorem marked_cylinder_slope_identity {c : Chart} (m : MarkedCylinder c) (iso : isochoric c)
    (s t : Generator 0) (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x)) :
    forceSlope (inverseCoord c) t (placed c c.base.coords) =
      -(m.E^2*forceSlope (placed c) s c.base.coords) := by
  apply matched_slopes_of_constant_pencil c iso s t _ _ _ push (marked_cylinder_constant_pencil m)
  simp only [BlockStress.conjugate,transpose_mul,transpose_transpose,cylinderResonanceTensor,diagonal_transpose,Matrix.mul_assoc]

end
end Ericksen.Plane
