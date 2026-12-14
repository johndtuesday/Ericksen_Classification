import Ericksen.ProperMetricCovariance

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- At a uniform dilation the row-wise divergence acquires exactly one
factor of the dilation when differentiating in the initial coordinates. -/
theorem scaled_stress_divergence (T : V → Mat) (s : ℝ) (x : V)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (s • x)) :
    divergence (fun z=>T (s • z)) x=s • divergence T (s • x) := by
  have sc:= (hasFDerivAt_id (𝕜:=ℝ) x).const_smul s
  ext i
  change (∑ j,partialD j (fun z=>T (s • z) i j) x)=s*(∑ j,partialD j (fun z=>T z i j) (s • x))
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
  have eq:=DFunLike.congr_fun (((reg i j).hasFDerivAt.comp x sc).fderiv) (basisVector j)
  simpa only [partialD,Function.comp_def,id_eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul] using eq

/-- For a fixed similarity consisting of a scale after a rigid motion,
a germ of strain covariance yields the inverse-scale law for its force.
The weight is expressed multiplicatively so the two scale factors are explicit. -/
theorem scaled_motion_force (T : V → Mat) (M : Motion) (s : ℝ) (x : V)
    (start : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) x)
    (finish : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (s • M.act x))
    (eq : ∀ᶠ y in 𝓝 x,T (s • M.act y)=BlockStress.conjugate M.Q (T y)) :
    s • divergence T (s • M.act x)=M.Q.mulVec (divergence T x) := by
  let U:=fun z : V=>T (s • z)
  have law : U =ᶠ[𝓝 (M.act x)] M.pushStress T:=by
    rw [←M.map_act];apply Filter.eventually_map.mpr
    filter_upwards [eq] with y h
    simpa only [U,Motion.pushStress,M.undo_act,BlockStress.conjugate] using h
  have div : divergence U (M.act x)=divergence (M.pushStress T) (M.act x):=by
    ext i;apply Finset.sum_congr rfl;intro j _
    have row : (fun z=>U z i j) =ᶠ[𝓝 (M.act x)] fun z=>M.pushStress T z i j := law.mono fun _ h=>congrFun (congrFun h i) j
    exact DFunLike.congr_fun (row.fderiv_eq (𝕜:=ℝ)) _
  rw [←scaled_stress_divergence T s _ finish,div,divergence_pushStress,M.undo_act]
  intro i;rw [M.undo_act];exact differentiableAt_pi.mpr (start i)

/-- Rigid motion obtained after factoring out the common radial expansion
from a proper flow about an arbitrary translated center. -/
def properRigidPart (D : Generator 1) (p : V) (t : ℝ) : Motion :=
  let s:=sphereRotation 0 D.spin
  ⟨rotationMatrix s t,orthogonal s t,Real.exp (-t) • p-linearPart s t p⟩

/-- Scaling the rigid part recovers the proper action with its translation. -/
theorem proper_ray_factor (D : Generator 1) (p x : V) (t : ℝ) :
    Real.exp t • (properRigidPart D p t).act x=properRay D p x t := by
  simp [properRigidPart,Motion.act,matrix_action,properRay,smul_add,smul_sub,smul_smul,←Real.exp_add];abel

/-- The force covector of the pullback Gram is invariant in the rotating,
expanding chart. This holds jointly in time and position for both spins. -/
theorem proper_force_covariance (D Y : Generator 1) (p q : V) (dp : D.field p=0) (yq : Y.field q=0)
    (F : V → V) (x : V) (reg : ContDiffAt ℝ 2 F x)
    (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ fderiv ℝ F y (D.field y)=Y.field (F y)) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0),Real.exp z.2 • divergence (pullMetric F) (properRay D p z.1 z.2)=
      linearPart (sphereRotation 0 D.spin) z.2 (divergence (pullMetric F) z.1) := by
  have near : Tendsto (fun z : V × ℝ=>properRay D p z.1 z.2) (𝓝 (x,0)) (𝓝 x):=by
    simpa only [(proper_ray_time D p x dp 0).1] using (proper_ray_joint_continuous D p).continuousAt (x:=(x,0)).tendsto
  have regular:=reg.eventually (by norm_num)
  filter_upwards [eventually_eventually_nhds.mpr (proper_metric_covariance D Y p q dp yq F x law),
    continuousAt_fst.tendsto.eventually regular,near.eventually regular] with z g a b
  have fixed : Tendsto (fun v : V=>(v,z.2)) (𝓝 z.1) (𝓝 z):=continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  rw [←proper_ray_factor,←matrix_action]
  apply scaled_motion_force _ (properRigidPart D p z.2) _ _ (pullMetric_diff F a)
  · rw [proper_ray_factor];exact pullMetric_diff F b
  · filter_upwards [fixed.eventually g] with y h
    rw [proper_ray_factor];exact h
end
end Ericksen.Plane.Dilation
