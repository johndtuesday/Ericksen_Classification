import Ericksen.RankStrainTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- The Fréchet derivative of the Cartesian strain evaluated on a vector,
with the same entries as the directional derivative used for spherical tensors. -/
theorem rank_tensor_fderiv {T : V → Mat} {x : V}
    (reg : ∀ i j,DifferentiableAt ℝ (fun y=>T y i j) x) (h : V) :
    fderiv ℝ T x h=tensorDirection T x h := by
  have rows (i) : DifferentiableAt ℝ (fun y=>T y i) x:=differentiableAt_pi.mpr (reg i)
  change fderiv ℝ (fun y i j=>T y i j) x h=_
  rw [fderiv_pi rows]
  ext i j
  change fderiv ℝ (fun y k=>T y i k) x h j=_
  rw [fderiv_pi (reg i)];rfl

/-- Product rule for a Cartesian matrix field acting on a moving vector. -/
theorem rank_column_product (T : V → Mat) (X e : V → V) (x : V)
    (reg : ∀ i j,DifferentiableAt ℝ (fun y=>T y i j) x) (de : DifferentiableAt ℝ e x) :
    Tilt.dir X (fun y=>(T y).mulVec (e y)) x=
      (fderiv ℝ T x (X x)).mulVec (e x)+(T x).mulVec (Tilt.dir X e x) := by
  have dv:=differentiableAt_pi.mp de
  have rows (i) : DifferentiableAt ℝ (fun y=>(T y).mulVec (e y) i) x :=
    DifferentiableAt.sum (u:=Finset.univ) fun j _=>(reg i j).mul (dv j)
  ext i
  rw [rank_tensor_fderiv reg]
  change fderiv ℝ (fun y k=>(T y).mulVec (e y) k) x (X x) i=_
  rw [fderiv_pi rows]
  change fderiv ℝ (fun y=>∑ j,T y i j*e y j) x (X x)=_
  rw [fderiv_sum (fun j _=>(reg i j).mul (dv j)),ContinuousLinearMap.sum_apply]
  change _=(∑ j,fderiv ℝ (fun y=>T y i j) x (X x)*e x j)+∑ j,T x i j*(fderiv ℝ e x (X x)) j
  rw [←Finset.sum_add_distrib,fderiv_pi dv]
  exact Finset.sum_congr rfl fun j _=>by simp [fderiv_mul (reg i j) (dv j),mul_comm,add_comm]

/-- Express any column of the strain in a fixed orthonormal row frame. -/
theorem rank_column_expansion (T B : Mat) (ort : B.transpose*B=1) (j : Fin 3) :
    let G:=BlockStress.conjugate B T
    T.mulVec (B j)=G 0 j • B 0+G 1 j • B 1+G 2 j • B 2 := by
  intro G
  have obs (i : Fin 3) : dot (T.mulVec (B j)) (B i)=G i j := by
    rw [show G i j=_ from conjugate_reading T B i j]
    change dotProduct _ _=_
    rw [dotProduct_comm]
    simp [dotProduct,mulVec,readTensor,Finset.mul_sum]
    congr 1;ext a;congr 1;ext b;ring
  simpa only [obs] using sphere_row_expansion B ort (T.mulVec (B j))

end
end Ericksen.Plane.Dilation
