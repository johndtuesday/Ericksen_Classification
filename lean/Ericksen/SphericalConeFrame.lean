import Ericksen.PureDilationAngularMetric

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Matrix

/-- Physical great circle of radius r through the radial row of a Cartesian frame. -/
def coneCircle (p : V) (r : ℝ) (E : Mat) (i : Fin 3) (t : ℝ) : V :=
  p+r • (Real.cos t • E 0+Real.sin t • E i)

/-- Parallel transport of the angular row j on the great circle in direction i;
the other angular row stays constant. Used with i,j in {1,2}. -/
def circleParallel (E : Mat) (i j : Fin 3) (t : ℝ) : V :=
  if i=j then Real.cos t • E j-Real.sin t • E 0 else E j

/-- Great-circle velocities contain the physical radius. -/
theorem cone_circle_velocity (p : V) (r : ℝ) (E : Mat) (i : Fin 3) :
    HasDerivAt (coneCircle p r E i) (r • E i) 0 := by
  unfold coneCircle
  simpa using ((((Real.hasDerivAt_cos 0).smul_const (E 0)).add
    ((Real.hasDerivAt_sin 0).smul_const (E i))).const_smul r).const_add p

/-- The derivative of the parallel vector is purely normal with coefficient
minus one in the direction of travel. -/
theorem circle_parallel_velocity (E : Mat) (i j : Fin 3) :
    HasDerivAt (circleParallel E i j) (if i=j then -E 0 else 0) 0 := by
  unfold circleParallel
  by_cases h : i=j
  · simpa [circleParallel,h] using (((Real.hasDerivAt_cos 0).smul_const (E j)).sub
      ((Real.hasDerivAt_sin 0).smul_const (E 0)))
  · simpa [circleParallel,h] using (hasDerivAt_const (0:ℝ) (E j))

/-- Bilinear evaluation of Cartesian tensor entries. -/
def readTensor (T : Mat) (u v : V) : ℝ := ∑ i,∑ j,u i*v j*T i j

/-- Derivative of each tensor entry in a physical Cartesian direction. -/
def tensorDirection (T : V → Mat) (x v : V) : Mat := fun i j=>fderiv ℝ (fun z=>T z i j) x v

/-- The ordinary product rule when a moving pair of vectors reads a tensor along a curve. -/
theorem curve_tensor_derivative {T : V → Mat} {X U W : ℝ → V} {x' u' w' : V} {t : ℝ}
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (X t))
    (dx : HasDerivAt X x' t) (du : HasDerivAt U u' t) (dw : HasDerivAt W w' t) :
    HasDerivAt (fun h=>readTensor (T (X h)) (U h) (W h))
      (readTensor (tensorDirection T (X t) x') (U t) (W t)+
       readTensor (T (X t)) u' (W t)+readTensor (T (X t)) (U t) w') t := by
  have entry (i j : Fin 3) := ((((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t du).mul
      ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t dw)).mul
      ((reg i j).hasFDerivAt.comp_hasDerivAt t dx))
  have h := HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ) (fun j _=>entry i j))
  convert h using 1
  simp [readTensor,tensorDirection,ContinuousLinearMap.proj_apply,Function.comp_apply,add_mul,Finset.sum_add_distrib] <;> ring

/-- The spherical divergence of the restricted physical angular block, evaluated
in a parallel orthonormal frame by the two geodesic derivatives. -/
def sphereBlockDiv (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (j : Fin 3) : ℝ :=
  ∑ a : Fin 2,deriv (fun t=>readTensor (T (coneCircle p r E a.succ t))
    (circleParallel E a.succ j t) (circleParallel E a.succ a.succ t)) 0

private theorem read_scale (T : Mat) (a : ℝ) (u v : V) :
    readTensor (a • T) u v=a*readTensor T u v := by
  simp only [readTensor,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  congr 1;ext i;congr 1;ext j;ring

/-- One angular summand contains the derivatives of both parallel frame slots. -/
theorem circle_tensor_reading (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (i j : Fin 3)
    (reg : ∀ a b,DifferentiableAt ℝ (fun z=>T z a b) (p+r • E 0)) :
    deriv (fun t=>readTensor (T (coneCircle p r E i t)) (circleParallel E i j t)
      (circleParallel E i i t)) 0 =
      r*readTensor (tensorDirection T (p+r • E 0) (E i)) (E j) (E i)-
      (if i=j then readTensor (T (p+r • E 0)) (E 0) (E i) else 0)-
      readTensor (T (p+r • E 0)) (E j) (E 0) := by
  have d := curve_tensor_derivative (T:=T) (by simpa [coneCircle] using reg)
    (cone_circle_velocity p r E i) (circle_parallel_velocity E i j) (circle_parallel_velocity E i i)
  rw [d.deriv]
  have sc (x v : V) : tensorDirection T x (r • v)=r • tensorDirection T x v := by ext; simp [tensorDirection]
  simp only [coneCircle,Real.cos_zero,one_smul,Real.sin_zero,zero_smul,add_zero,sc,read_scale]
  by_cases h : i=j <;> simp [h,circleParallel,readTensor,Finset.sum_neg_distrib,sub_eq_add_neg]

/-- Orthogonal resolution of the Cartesian divergence in an arbitrary rotated frame.
Column orthogonality alone suffices for this contraction. -/
theorem frame_divergence (T : V → Mat) (x v : V) (E : Mat) (unit : E.transpose*E=1) :
    ∑ a,readTensor (tensorDirection T x (E a)) v (E a)=dot v (divergence T x) := by
  let L (i j : Fin 3) := fderiv ℝ (fun z=>T z i j) x
  have ex (i j a : Fin 3) : L i j (E a)=∑ k,E a k*L i j (basisVector k) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg (L i j) (basis_sum (E a))).symm
  have col (j k : Fin 3) : (∑ a,E a j*E a k)=if j=k then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun A : Mat=>A j k) unit
  change (∑ a,∑ i,∑ j,v i*E a j*L i j (E a))=_
  simp only [ex,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold dot divergence
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.sum_comm]
  calc
    _=∑ k,(∑ a,E a j*E a k)*(v i*L i j (basisVector k)) := by
      simp only [Finset.sum_mul];congr 1;ext k;congr 1;ext a;ring
    _=_ := by simp [col,L]

/-- For a symmetric degree-zero stress the actual Cartesian force times physical
radius is the spherical divergence of its angular block plus three mixed entries. -/
theorem angular_cone_divergence (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (a : Fin 2)
    (unit : E.transpose*E=1) (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (p+r • E 0))
    (radial : tensorDirection T (p+r • E 0) (E 0)=0)
    (sym : ∀ i j,T (p+r • E 0) i j=T (p+r • E 0) j i) :
    r*dot (E a.succ) (divergence T (p+r • E 0)) =
      sphereBlockDiv T p r E a.succ+3*readTensor (T (p+r • E 0)) (E a.succ) (E 0) := by
  have swap (u v : V) : readTensor (T (p+r • E 0)) u v=readTensor (T (p+r • E 0)) v u := by
    unfold readTensor;rw [Finset.sum_comm];congr 1;ext i;congr 1;ext j;rw [sym i j];ring
  rw [←frame_divergence T _ _ E unit,Fin.sum_univ_three,radial]
  have zero (v w : V) : readTensor 0 v w=0 := by simp [readTensor]
  fin_cases a <;> simp [sphereBlockDiv,Fin.sum_univ_two,circle_tensor_reading T p r E _ _ reg,zero]
  all_goals rw [swap (E 0)];ring

end
end Ericksen.Plane.Dilation
