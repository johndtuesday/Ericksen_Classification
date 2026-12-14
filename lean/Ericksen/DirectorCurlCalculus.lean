import Ericksen.DirectorAlignmentWork

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix

/-- Axial vector of the antisymmetric part of a Cartesian Jacobian, with the
output index first. This convention gives the usual oriented curl. -/
def axialCurl (J : Mat) : V :=
  ![J 2 1-J 1 2, J 0 2-J 2 0, J 1 0-J 0 1]

/-- The curl built from the actual three scalar Cartesian components. -/
def directorCurl (e : V → V) (x : V) : V := axialCurl (chartJac e x)

/-- A twice continuously differentiable field has a C¹ Cartesian curl at the mark. -/
theorem director_curl_regular {e : V → V} {x : V} (reg : ContDiffAt ℝ 2 e x) :
    ContDiffAt ℝ 1 (directorCurl e) x := by
  have entry (i j : Fin 3) : ContDiffAt ℝ 1 (fun z=>chartJac e z i j) x :=
    ((contDiffAt_pi.mp reg i).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact (entry 2 1).sub (entry 1 2)
  · exact (entry 0 2).sub (entry 2 0)
  · exact (entry 1 0).sub (entry 0 1)

/-- Regularity of the scalar helicity in the archived own-line statement. -/
theorem director_helicity_regular {e : V → V} {x : V} (reg : ContDiffAt ℝ 2 e x) :
    ContDiffAt ℝ 1 (directorHelicity e) x := by
  change ContDiffAt ℝ 1 (fun y=>∑ i,e y i*directorCurl e y i) x
  exact ContDiffAt.sum fun i _=>((contDiffAt_pi.mp reg i).of_le (by decide)).mul
    (contDiffAt_pi.mp (director_curl_regular reg) i)

/-- The divergence of the actual curl vanishes by symmetry of the Cartesian second derivative. -/
theorem director_div_curl_zero {e : V → V} {x : V} (reg : ContDiffAt ℝ 2 e x) :
    vectorDiv (directorCurl e) x=0 := by
  have entry (i j : Fin 3) : DifferentiableAt ℝ (partialD j (fun y=>e y i)) x :=
    (((contDiffAt_pi.mp reg i).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have swap (i j k : Fin 3) : partialD i (partialD j (fun y=>e y k)) x =
      partialD j (partialD i (fun y=>e y k)) x := by
    have eq := commutes_on_scalar (fun _=>basisVector i) (fun _=>basisVector j) (fun y=>e y k) x
      (contDiffAt_pi.mp reg k) (differentiableAt_const _) (differentiableAt_const _)
    simpa [partialD,along,bracket,sub_eq_zero] using eq
  have sub (i j k l m : Fin 3) : partialD i (fun y=>partialD j (fun z=>e z k) y-partialD l (fun z=>e z m) y) x=
      partialD i (partialD j (fun z=>e z k)) x-partialD i (partialD l (fun z=>e z m)) x :=
    DFunLike.congr_fun (fderiv_sub (entry k j) (entry m l)) _
  rw [vectorDiv,Fin.sum_univ_three]
  rw [show partialD 0 (fun z=>directorCurl e z 0) x = _ from sub 0 1 2 2 1,
      show partialD 1 (fun z=>directorCurl e z 1) x = _ from sub 1 2 0 0 2,
      show partialD 2 (fun z=>directorCurl e z 2) x = _ from sub 2 0 1 1 0]
  linear_combination swap 0 1 2 - swap 0 2 1 + swap 1 2 0

/-- Curl of a scalar multiple, with the scalar gradient written in Cartesian components. -/
theorem director_curl_smul (q : V → ℝ) (e : V → V) {x : V}
    (dq : DifferentiableAt ℝ q x) (de : DifferentiableAt ℝ e x) :
    directorCurl (fun z=>q z • e z) x =
      crossProduct (fun i=>partialD i q x) (e x) + q x • directorCurl e x := by
  have prod (i j : Fin 3) : chartJac (fun z=>q z • e z) x i j =
      q x*chartJac e x i j + e x i*partialD j q x :=
    Tilt.along_product (fun _=>basisVector j) dq (differentiableAt_pi.mp de i)
  ext i; fin_cases i <;>
    simp [directorCurl,axialCurl,cross_apply,prod,Matrix.cons_val_two] <;> ring

end
end Ericksen.Plane.Dilation
