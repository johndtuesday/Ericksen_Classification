import Ericksen.CylindricalForceRay

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair Compatibility Tilt

/-- Zero angular and axial coordinate derivatives identify a scalar germ
with its restriction to the radial line. The segment stays inside one ball. -/
theorem radial_restriction {F : V → ℝ} (R : ℝ)
    (law : ∀ᶠ x in 𝓝 (ray 0 R),DifferentiableAt ℝ F x ∧
      partialD 1 F x=0 ∧ partialD 2 F x=0) :
    ∀ᶠ x in 𝓝 (ray 0 R),F x=F (ray 0 (x 0)) := by
  obtain ⟨δ,hd,B⟩:=Metric.mem_nhds_iff.mp law
  have proj : ContinuousAt (fun x : V => ray 0 (x 0)) (ray 0 R) :=
    by
      apply continuousAt_pi.mpr
      intro i
      fin_cases i
      · exact (continuous_apply (0 : Fin 3)).continuousAt
      · exact continuousAt_const
      · exact continuousAt_const
  have both := proj.eventually (Metric.ball_mem_nhds (ray 0 R) hd)
  filter_upwards [both,Metric.ball_mem_nhds (ray 0 R) hd] with y hx hy
  let x:=ray 0 (y 0)
  let line:=AffineMap.lineMap (k:=ℝ) x y
  have decomp : y-x=y 1 • basisVector 1+y 2 • basisVector 2 := by
    ext i; fin_cases i <;> simp [x,ray,basisVector]
  have deriv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt (fun z => F (line z)) 0 t := by
    have h:=B ((convex_ball (ray 0 R) δ).mapsTo_lineMap hx hy ht)
    change DifferentiableAt ℝ F (line t) ∧ _ at h
    have e:=h.1.hasFDerivAt.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a:=x) (b:=y))
    change HasDerivAt (fun z => F (line z)) (fderiv ℝ F (line t) (y-x)) t at e
    rw [decomp,map_add,map_smul,map_smul,show fderiv ℝ F (line t) (basisVector 1)=0 from h.2.1,
      show fderiv ℝ F (line t) (basisVector 2)=0 from h.2.2,smul_zero,smul_zero,zero_add] at e
    exact e
  have eq:=constant_of_has_deriv_right_zero (f:=fun t=>F (line t))
    (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (deriv t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) 1 (show (1:ℝ)∈Icc 0 1 by simp)
  simpa [line,x] using eq

/-- In cylindrical parameters, the angular and axial parameter columns
are the original angular and axial Cartesian generator velocities. -/
theorem cylinder_orbit_columns (p : V) :
    fderiv ℝ F3.source p (basisVector 1)=angularGenerator.field (F3.source p) ∧
    fderiv ℝ F3.source p (basisVector 2)=basisVector 2 := by
  rw [←mat_action,←mat_action,F3.source_jac,angular_model]
  constructor <;> ext i <;> fin_cases i <;> simp [F3.source,cyl,model,F3.rotation,F3.scaleColumns,
    mulVec_mulVec,mulVec,mul_apply,basisVector,Fin.sum_univ_three,dotProduct] <;> ring

/-- Cartesian metric in cylindrical parameters equals the metric on the
radial section, in the same parameter basis, throughout a neighborhood. -/
theorem polar_metric_from_ray (c : Chart) {R : ℝ} (base : c.base.coords=ray 0 R)
    (h k : Generator 0)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (angularGenerator.field x)=h.field (placed c x))
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=k.field (placed c x)) :
    let F:=placed c ∘ F3.source
    ∀ᶠ p in 𝓝 (ray 0 R),pullMetric F p=pullMetric F (ray 0 (p 0)) := by
  let F:=placed c ∘ F3.source
  have mark : F3.source (ray 0 R)=c.base.coords := by rw [base]; ext i; fin_cases i <;> simp [F3.source,ray,cyl]
  have path : Tendsto F3.source (𝓝 (ray 0 R)) (𝓝 c.base.coords) := mark ▸ (cylinder_smooth _).continuousAt.tendsto
  have reg (x) (hx : x∈c.source) : ContDiffAt ℝ 2 (placed c) x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have source:=path.eventually (c.openSource.mem_nhds c.hasBase)
  have pushes : ∀ᶠ p in 𝓝 (ray 0 R),fderiv ℝ F p (basisVector 1)=h.field (F p) ∧
      fderiv ℝ F p (basisVector 2)=k.field (F p) := by
    filter_upwards [source,path.eventually pair,path.eventually ax] with p hp gp zp
    dsimp only [F]; rw [fderiv_comp p ((reg _ hp).differentiableAt (by norm_num)) ((cylinder_smooth _).differentiableAt (by norm_num))]
    simpa only [ContinuousLinearMap.comp_apply,(cylinder_orbit_columns p).1,(cylinder_orbit_columns p).2] using And.intro gp zp
  have entry (i j : Fin 3) := radial_restriction (F:=fun x=>pullMetric F x i j) R (by
    filter_upwards [source,eventually_eventually_nhds.mpr pushes] with x hx near
    have sm:= (reg _ hx).comp x (cylinder_smooth x)
    have zero (z : Fin 3) (t : Generator 0) (push : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (basisVector z)=t.field (F y)) :
        partialD z (fun y=>pullMetric F y i j) x=0 := by
      have law:=matched_reading F (constantTranslation (basisVector z)) t sm
        (by simpa only [constantTranslation_field] using push) i j
      change fderiv ℝ _ x ((constantTranslation _).field x)=_ at law
      rw [constantTranslation_field] at law
      simpa [partialD,constantTranslation,derivativeMetric,dot] using law
    exact ⟨pullMetric_diff F sm i j,zero 1 h (near.mono fun _ e=>e.1),zero 2 k (near.mono fun _ e=>e.2)⟩)
  filter_upwards [(Filter.eventually_all.mpr fun i=> Filter.eventually_all.mpr (entry i))] with p hp
  exact Matrix.ext fun i j=>hp i j

end
end Ericksen.Plane
