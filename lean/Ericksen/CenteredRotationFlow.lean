import Ericksen.OrbitSignedStrain

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- At a zero of a Euclidean generator the flow is stationary at every time. -/
theorem fixed_rotation_center (g : Generator 0) (p : V) (hp : g.field p=0) (t : ℝ) :
    act g t p=p := by
  have der (i : Fin 3) (s : ℝ) : HasDerivAt (fun u=>act g u p i) 0 s:=by
    have d:=(ContinuousLinearMap.proj (R:=ℝ) i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (act_time g s p)
    simpa only [velocity_transport,hp,map_zero,Pi.zero_apply,ContinuousLinearMap.proj_apply] using d
  ext i
  simpa only [act_zero] using is_const_of_deriv_eq_zero (fun s=>(der i s).differentiableAt) (fun s=>(der i s).deriv) t 0

/-- The displacement from a fixed center is transported by the linear
orthogonal action, at arbitrary time and at every material point. -/
theorem rotation_about_center (g : Generator 0) (p : V) (hp : g.field p=0) (t : ℝ) (x : V) :
    act g t x=p+linearPart g t (x-p) := by
  conv_rhs => lhs;rw [←fixed_rotation_center g p hp t]
  have split : ((x,1):H)=(p,1)+(x-p,0):=by ext <;> simp
  change (evolution g t (x,1)).1=(evolution g t (p,1)).1+(evolution g t (x-p,0)).1
  rw [split,map_add];rfl

/-- A scalar first integral on a material neighborhood is fixed on a
two-sided time interval of each orbit based there. -/
theorem orbit_scalar_integral (g : Generator 0) (f : V → ℝ) (x : V)
    (h : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y ∧ along g.field f y=0) :
    (fun t=>f (act g t x)) =ᶠ[𝓝 0] fun _=>f x := by
  have tend : Tendsto (fun t=>act g t x) (𝓝 0) (𝓝 x):=by simpa only [act_zero] using (act_time g 0 x).continuousAt.tendsto
  have d : ∀ᶠ t in 𝓝 (0:ℝ),HasFDerivAt (fun s=>f (act g s x)) (0:ℝ →L[ℝ] ℝ) t := by
    filter_upwards [tend.eventually h] with t ht
    have q:=ht.1.hasFDerivAt.comp_hasDerivAt t (act_time g t x)
    have zero : fderiv ℝ f _ _=0:=ht.2
    convert q.hasFDerivAt using 1
    ext;simp [zero]
  simpa only [act_zero] using stationary_longitude_germ d

/-- Row frame transported by the linear part of a Euclidean flow. -/
def orbitRuler (g : Generator 0) (B : Mat) (t : ℝ) : Mat := fun i=>linearPart g t (B i)

/-- The transported row matrix is B Q-transpose and is orthogonal for
all times if B is orthogonal. -/
theorem orbit_ruler_matrix (g : Generator 0) (B : Mat) (ort : B.transpose*B=1) (t : ℝ) :
    orbitRuler g B t=B*(rotationMatrix g t).transpose ∧ (orbitRuler g B t).transpose*orbitRuler g B t=1 := by
  have eq : orbitRuler g B t=B*(rotationMatrix g t).transpose:=by
    ext i j;rw [show orbitRuler g B t i j= _ from congrFun (matrix_action g t (B i)).symm j]
    change (∑ a,(rotationMatrix g t) j a*B i a)=∑ a,B i a*(rotationMatrix g t) j a
    exact Finset.sum_congr rfl fun a _=>mul_comm _ _
  refine ⟨eq,?_⟩
  rw [eq,Matrix.transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc B.transpose B,ort,one_mul]
  exact mul_eq_one_comm.mp (orthogonal g t)

end
end Ericksen.Plane.Dilation
