import Ericksen.HomogeneousAngularNorm

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Cartesian

/-- Divergence of a symmetric Cartesian stress acting on the Euler field.
The derivative of the field contributes the full three-dimensional trace. -/
theorem euler_metric_current_divergence (T : V → Mat) (x : V)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z => T z i j) x)
    (sym : ∀ᶠ z in 𝓝 x,∀ i j,T z i j=T z j i) :
    vectorDiv (fun z => (T z).mulVec z) x=dot (divergence T x) x+(T x).trace := by
  have row (i j : Fin 3) : partialD i (fun z : V => T z i j*z j) x =
      partialD i (fun z => T z j i) x*x j + T x i j*basisVector i j := by
    have eq : (fun z => T z i j)=ᶠ[𝓝 x] fun z => T z j i := sym.mono fun _ h => h i j
    let pr := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)
    have d := (reg i j).hasFDerivAt.mul (pr.hasFDerivAt (x:=x))
    change fderiv ℝ (fun z => T z i j*pr z) x (basisVector i) = _
    rw [d.fderiv]
    simp [pr,partialD,eq.fderiv_eq,mul_comm,add_comm]
  have diag (i : Fin 3) : (∑ j,T x i j*basisVector i j)=T x i i := by simp [basisVector]
  unfold vectorDiv
  change (∑ i,partialD i (fun z => ∑ j,T z i j*z j) x)=_
  have expand (i : Fin 3) : partialD i (fun z => ∑ j,T z i j*z j) x =
      ∑ j,partialD i (fun z => T z i j*z j) x := by
    simp only [partialD,fderiv_sum (fun j _ => (reg i j).mul (differentiableAt_apply j x)),ContinuousLinearMap.sum_apply]
  simp only [expand,row,Finset.sum_add_distrib,diag]
  congr 1
  rw [Finset.sum_comm]
  simp only [dot,divergence,Finset.sum_mul,partialD]

/-- Directional derivative of squared Euclidean norm after placement. -/
theorem placed_norm_partial (f : V → V) {x : V} (df : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialD i (fun z => dot (f z) (f z)) x=2*dot (f x) (fderiv ℝ f x (basisVector i)) := by
  have h := Tilt.dot_derivative (fun _ => basisVector i) f f df df
  change partialD i _ x=dot (fderiv ℝ f x (basisVector i)) (f x)+_ at h
  rw [h,show dot (fderiv ℝ f x (basisVector i)) (f x) = dot (f x) (fderiv ℝ f x (basisVector i)) from dotProduct_comm ..]
  change _+dot (f x) (fderiv ℝ f x (basisVector i))=_
  ring

/-- Both normalized matching laws identify the Cartesian norm gradient
with the difference of Euler and rotational material currents. -/
theorem normalized_norm_current (f : V → V) (s t : Generator 0) (η : ℝ) {x : V}
    (df : DifferentiableAt ℝ f x)
    (rot : fderiv ℝ f x (s.field x)=t.field (f x))
    (euler : fderiv ℝ f x x=f x+η • t.field (f x)) (i : Fin 3) :
    partialD i (fun z => dot (f z) (f z)) x =
      2*((pullMetric f x).mulVec x i-η*killingFlux (pullMetric f) s x i) := by
  have gram (v : V) : (pullMetric f x).mulVec v i =
      dot (fderiv ℝ f x v) (fderiv ℝ f x (basisVector i)) := by
    rw [pullMetric,chartJac_eq df,←mulVec_mulVec,mat_action]
    change (∑ j,jac f x j i * fderiv ℝ f x v j)=_
    simp [dot,jac,mul_comm]
  rw [placed_norm_partial f df,killingFlux,gram,gram,euler,rot]
  change _=2*(dotProduct (f x+η • t.field (f x)) _-η*dotProduct _ _)
  rw [add_dotProduct,smul_dotProduct]; simp; rfl

/-- Cartesian trace-pressure identity for a placement matching the
specified Euler and Killing fields on a neighborhood of the point. -/
theorem homogeneous_cartesian_norm_laplacian (f : V → V) (s t : Generator 0) (η : ℝ) (x : V)
    (reg : ContDiffAt ℝ 2 f x)
    (rot : ∀ᶠ z in 𝓝 x,fderiv ℝ f z (s.field z)=t.field (f z))
    (euler : ∀ᶠ z in 𝓝 x,fderiv ℝ f z z=f z+η • t.field (f z)) :
    shearLaplacian (fun z => dot (f z) (f z)) x =
      2*(dot (divergence (pullMetric f) x) x+(pullMetric f x).trace-η*forceSlope f s x) := by
  let T := pullMetric f
  let E := fun z : V => (T z).mulVec z
  let Y := killingFlux T s
  have sy : ∀ᶠ z in 𝓝 x,∀ i j,T z i j=T z j i := Eventually.of_forall (pullMetric_symmetric f)
  have entry := pullMetric_diff f reg
  have dE (i : Fin 3) : DifferentiableAt ℝ (fun z => E z i) x := by
    change DifferentiableAt ℝ (fun z => ∑ j,pullMetric f z i j*z j) x
    exact DifferentiableAt.sum fun j _ => (entry i j).mul (differentiableAt_apply j x)
  have ds : DifferentiableAt ℝ s.field x := by
    change DifferentiableAt ℝ (fun z => (0:ℝ) • z+s.rotation z+s.translation) x
    simp
  have dY (i : Fin 3) : DifferentiableAt ℝ (fun z => Y z i) x := by
    change DifferentiableAt ℝ (fun z => ∑ j,pullMetric f z i j*s.field z j) x
    exact DifferentiableAt.sum fun j _ => (entry i j).mul (differentiableAt_pi.mp ds j)
  have each (i : Fin 3) : partialD i (partialD i (fun z => dot (f z) (f z))) x =
      2*(partialD i (fun z => E z i) x-η*partialD i (fun z => Y z i) x) := by
    have g : partialD i (fun z => dot (f z) (f z)) =ᶠ[𝓝 x] fun z => 2*(E z i-η*Y z i) := by
      filter_upwards [reg.eventually (by norm_num),rot,euler] with z r u v
      exact normalized_norm_current f s t η (r.differentiableAt (by norm_num)) u v i
    simp only [partialD,g.fderiv_eq,fderiv_const_mul ((dE i).sub ((differentiableAt_const η).mul (dY i))),
      fderiv_sub (dE i) ((differentiableAt_const η).mul (dY i)),fderiv_const_mul (dY i),
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_eq_mul]
  rw [←euler_metric_current_divergence T x entry sy,forceSlope,←killing_flux_div T s entry sy]
  simp only [shearLaplacian,each,vectorDiv,←Finset.mul_sum,Finset.sum_sub_distrib,E,Y]

end
end Ericksen.Plane
