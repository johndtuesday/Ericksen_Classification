import Ericksen.CylinderSection

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame

/-- Squared Euclidean distance to the line through the center parallel to the spin. -/
def orbitRadiusSq (g : Generator 0) (center x : V) : ℝ :=
  dot (foot g.spin (x-center)) (foot g.spin (x-center))

/-- A fixed rotating or pitched generator, a point on its axis and physical
marks eventually lying in one compact positive radial band. -/
structure AngularBand (g : Generator 0) (p : ℕ → V) where
  center : V
  spin_ne : g.spin≠0
  on_axis : g.rotation (g.field center)=0
  inner : ℝ
  outer : ℝ
  positive : 0 < inner
  radii : ∀ᶠ n in atTop,orbitRadiusSq g center (p n)∈Icc (inner^2) (outer^2)
  ordered : inner≤outer

/-- Nonzero spin always has an axis point, including with nonzero axial pitch. -/
theorem exists_angular_center (g : Generator 0) (nz : g.spin≠0) :
    ∃ center,g.rotation (g.field center)=0 := by
  obtain ⟨p,h,_,form⟩:=g.killing_forms.2 nz
  have eq:=form 0
  simp only [add_zero,map_zero] at eq
  exact ⟨p,by rw [eq,map_smul,g.rotation_eq_cross,cross_self,smul_zero]⟩

/-- The unscaled squared-speed differential of an actual Euclidean Killing generator. -/
theorem squared_speed_differential (g : Generator 0) (x w : V) :
    fderiv ℝ (speedSq g) x w=2*dot (g.field x) (g.rotation w) := by
  have d : HasFDerivAt g.field g.rotation x := by simpa [Generator.field] using g.rotation.hasFDerivAt.add_const g.translation (x:=x)
  have h:=Tilt.dot_derivative (fun _ => w) g.field g.field d.differentiableAt d.differentiableAt
  change fderiv ℝ (speedSq g) x w=dot (fderiv ℝ g.field x w) (g.field x)+dot (g.field x) (fderiv ℝ g.field x w) at h
  rw [h,d.fderiv,show dot (g.rotation w) (g.field x)=dot (g.field x) (g.rotation w) from dotProduct_comm _ _]; ring

/-- Rotation of the unscaled velocity is the inward radial vector times the
squared angular frequency. The axial pitch cancels. -/
theorem centripetal_vector (g : Generator 0) (center x : V) (nz : g.spin≠0)
    (axis : g.rotation (g.field center)=0) :
    g.rotation (g.field x)=-(dot g.spin g.spin) • foot g.spin (x-center) := by
  have eq : g.field x = g.field center+g.rotation (x-center) := by simp [Generator.field,map_sub]; abel
  rw [eq,map_add,axis,zero_add,g.rotation_eq_cross,g.rotation_eq_cross]
  let w:=g.spin; let z:=x-center
  change crossProduct w (crossProduct w z)=-(dot w w) • (z-((dot w w)⁻¹*(axisForm w z)) • w)
  have nn : dot w w≠0 := fun h => nz (dotProduct_self_eq_zero.mp h)
  rw [axisForm_apply,smul_sub,smul_smul,show -(dot w w)*((dot w w)⁻¹*dot w z)= -dot w z by field_simp; ring]
  funext i; fin_cases i <;> simp [crossProduct,dot,Fin.sum_univ_three,smul_eq_mul] <;> ring

/-- The squared length of the physical centripetal vector is frequency to the
fourth power times squared distance to the axis. -/
theorem centripetal_square (g : Generator 0) (center x : V) (nz : g.spin≠0)
    (axis : g.rotation (g.field center)=0) :
    dot (g.rotation (g.field x)) (g.rotation (g.field x))=(dot g.spin g.spin)^2*orbitRadiusSq g center x := by
  rw [centripetal_vector g center x nz axis]
  change dotProduct (_ • _) (_ • _) = _*dotProduct _ _
  rw [smul_dotProduct,dotProduct_smul]; simp only [smul_eq_mul]; ring

/-- Convert the geometric radial band into a lower bound at the limiting
Cartesian velocity. The marks themselves need no convergent subsequence. -/
theorem AngularBand.limit_square {g p} (band : AngularBand g p) {Y : V}
    (limit : Tendsto (fun n => g.field (p n)) atTop (𝓝 Y)) :
    (dot g.spin g.spin*band.inner)^2≤dot (g.rotation Y) (g.rotation Y) := by
  have cv:=g.rotation.continuous.continuousAt.tendsto.comp limit
  have dots : Tendsto (fun n => dot (g.rotation (g.field (p n))) (g.rotation (g.field (p n)))) atTop
      (𝓝 (dot (g.rotation Y) (g.rotation Y))) :=
    tendsto_finset_sum _ (fun i _ => (tendsto_pi_nhds.mp cv i).mul (tendsto_pi_nhds.mp cv i))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds dots
  exact band.radii.mono fun n hn => by
    dsimp only
    rw [centripetal_square _ _ _ band.spin_ne band.on_axis,mul_pow]
    exact mul_le_mul_of_nonneg_left hn.1 (sq_nonneg _)

end
end Ericksen.Plane
