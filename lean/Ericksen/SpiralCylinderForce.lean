import Ericksen.SpiralCylinderMap
import Ericksen.PhysicalSpherePressureTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Meridian Matrix BlockStress

/-- The inverse ordering used by the cylindrical stress basis places the axial entry first. -/
def spiralGramBlock (a b s : ℝ) : Block := ⟨b^2,a^2*(1+s^2),a^2*s,a^2⟩

/-- The Gram of the moving derivative block in axial, radial and circumferential order. -/
theorem spiral_gram_permutation (a b s : ℝ) :
    let L:=logShearBlock a 1 s b
    L.transpose*L=conjugate F5.perm (spiralGramBlock a b s).mat := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [logShearBlock,spiralGramBlock,conjugate,F5.perm,Block.mat,transpose_apply,mul_apply,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

/-- The actual pullback metric on the complement of the axis is the rotating cylindrical tensor. -/
theorem spiral_cylinder_gram (a b s d : ℝ) (x : V) (hx : 0<radiusSq x) :
    pullMetric (spiralCylinder a b s d) x=F5.tensor (spiralGramBlock a b s) x := by
  obtain ⟨q,hr,rfl⟩:=positive_cylinder_rep x hx
  rw [pullMetric,chartJac_eq (spiral_cylinder_analytic _ _ _ _ _ hx).differentiableAt,
    spiral_cylinder_gradient _ _ _ _ q hr,F3.source,←F5.tensor_at_cyl _ _ _ _ hr]
  let R:=F3.rotation (q 1);let T:=F3.rotation (q 1+s*Real.log (q 0)+d)
  let L:=logShearBlock a 1 s b
  change (T*L*R.transpose).transpose*(T*L*R.transpose)=conjugate (R*F5.perm) (spiralGramBlock a b s).mat
  have h : T.transpose*T=1:=F3.rotation_transpose_mul _
  rw [transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc T.transpose T,h,one_mul]
  rw [←Matrix.mul_assoc L.transpose L,show L.transpose*L=_ from spiral_gram_permutation a b s]
  simp only [conjugate,transpose_mul,Matrix.mul_assoc]

/-- Positive squared radius persists on a Cartesian neighborhood. -/
theorem off_axis_radius_neighborhood {x : V} (hx : 0<radiusSq x) : ∀ᶠ v in 𝓝 x,0<radiusSq v :=
  ((continuous_apply (0:Fin 3)).mul (continuous_apply 0) |>.add
    ((continuous_apply (1:Fin 3)).mul (continuous_apply 1))).continuousAt.eventually (lt_mem_nhds hx)

/-- The radial and angular coefficients of the actual trace force are a²s² and 2a²s. -/
theorem spiral_cylinder_force (a b s d : ℝ) (x : V) (hx : 0<radiusSq x) :
    divergence (pullMetric (spiralCylinder a b s d)) x=F5.force (a^2*s^2) (2*a^2*s) x := by
  have eq:=Meridian.divergence_germ_congr ((off_axis_radius_neighborhood hx).mono fun v hv=>spiral_cylinder_gram a b s d v hv)
  rw [eq.self_of_nhds,F5.tensor_div _ _ hx]
  congr 2 <;> simp [spiralGramBlock] <;> ring

/-- Local physical pressure potentials exist off the axis, including where the one-turn period is nonzero. -/
theorem spiral_cylinder_local_pressure (a b s d : ℝ) (x : V) (hx : 0<radiusSq x) :
    ∃ P,pressureBalances (pullMetric (spiralCylinder a b s d)) P x := by
  obtain ⟨P,h⟩:=(F5.tensor_pressure (spiralGramBlock a b s) x hx).2
  refine ⟨P,?_⟩
  have eq:=Meridian.divergence_germ_congr ((off_axis_radius_neighborhood hx).mono fun v hv=>spiral_cylinder_gram a b s d v hv)
  filter_upwards [eq,h] with v he hp
  exact ⟨hp.1,fun i=>(congrFun he i).trans (hp.2 i)⟩

/-- Reading the force on the unit-rate angular velocity gives a constant at every nonaxial mark. -/
theorem spiral_cylinder_angular_work (a b s d : ℝ) (x : V) (hx : 0<radiusSq x) :
    dot (divergence (pullMetric (spiralCylinder a b s d)) x) (![-x 1,x 0,0])=2*a^2*s := by
  rw [spiral_cylinder_force _ _ _ _ _ hx]
  simp [dot,F5.force,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  field_simp [hx.ne'];simp only [radiusSq];ring

end
end Ericksen.Plane.Dilation
