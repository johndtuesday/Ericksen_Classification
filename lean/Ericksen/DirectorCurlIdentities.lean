import Ericksen.DirectorFrameReadings

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- The Cartesian curl in the manuscript's spatial orientation. The first
matrix index is the field component and the second is the derivative direction. -/
def directorCurl (m : V → V) (y : V) : V :=
  ![jac m y 2 1-jac m y 1 2,jac m y 0 2-jac m y 2 0,jac m y 1 0-jac m y 0 1]

/-- Alternating the two physical direction readings of a field derivative
evaluates its Cartesian curl against the oriented area vector. -/
theorem director_curl_area (m : V → V) (x v h : V) :
    dot (fderiv ℝ m x v) h-dot (fderiv ℝ m x h) v=dot (directorCurl m x) (crossProduct v h) := by
  rw [←mat_action,←mat_action]
  simp [directorCurl,Matrix.mulVec,dotProduct,dot,Fin.sum_univ_three,cross_apply]; ring

/-- Along a unit director with normal acceleration, its full curl is
determined by the scalar twist and the measured normal acceleration. -/
theorem director_curl_decomposition {m : V → V} {x g : V} {q : ℝ} (dm : DifferentiableAt ℝ m x)
    (unit : ∀ᶠ y in 𝓝 x,dot (m y) (m y)=1) (acc : fderiv ℝ m x (m x)=q • g) :
    directorCurl m x = dot (m x) (directorCurl m x) • m x - q • crossProduct g (m x) := by
  have norm (j : Fin 3) : dot (pd j m x) (m x)=0 := by
    have h := pd_congr (g:=fun _ : V => (1:ℝ)) unit j
    rw [normal_pd_dot dm dm,show dot (m x) (pd j m x)=dot (pd j m x) (m x) by simp only [dot,mul_comm]] at h
    simp [pd] at h ⊢; linarith
  have tr : (jac m x).transpose.mulVec (m x)=0 := funext fun j => norm j
  have id : crossProduct (m x) (directorCurl m x) = (jac m x).transpose.mulVec (m x) - (jac m x).mulVec (m x) := by
    ext i; fin_cases i <;> simp [directorCurl,cross_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  rw [tr,mat_action,acc,zero_sub] at id
  have triple (a b : V) : crossProduct a (crossProduct a b)=dot a b • a-dot a a • b := by
    ext i; fin_cases i <;> simp [dot,cross_apply,Fin.sum_univ_three] <;> ring
  have h := congrArg (crossProduct (m x)) id
  rw [triple,unit.self_of_nhds,one_smul] at h
  have orient : crossProduct (m x) (-(q • g))=q • crossProduct g (m x) := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  rw [orient] at h
  rw [←h]; abel

/-- The divergence of the gradient cross director vanishes. This follows
from the Hessian symmetry and the curl decomposition, with no coordinate chart. -/
theorem companion_divergence {u : V → ℝ} {m : V → V} {x : V} {q : ℝ}
    (su : ContDiffAt ℝ 2 u x) (dm : DifferentiableAt ℝ m x)
    (unit : ∀ᶠ y in 𝓝 x,dot (m y) (m y)=1)
    (perp : dot (m x) (invariantGradient u x)=0) (acc : fderiv ℝ m x (m x)=q • invariantGradient u x) :
    (jac (fun y => crossProduct (invariantGradient u y) (m y)) x).trace=0 := by
  let g := invariantGradient u
  have dg : DifferentiableAt ℝ g x := differentiableAt_pi.mpr fun i =>
    (normal_pd_regular (k:=1) su i).differentiableAt (by decide)
  have gp (i j : Fin 3) : jac g x i j=pd j (pd i u) x :=
    (DFunLike.congr_fun ((hasFDerivAt_pi'.mp dg.hasFDerivAt i).fderiv) (basisVector j)).symm
  have curl : directorCurl g x=0 := by
    ext i; fin_cases i <;> simp [directorCurl,gp,normal_pd_commute su]
  have rate (i j : Fin 3) : jac (fun y => crossProduct (g y) (m y)) x i j=
      (crossProduct (pd j g x) (m x)+crossProduct (g x) (pd j m x)) i := by
    exact congrFun (cross_reading_derivative dg dm (basisVector j)) i
  have div : (jac (fun y => crossProduct (g y) (m y)) x).trace =
      dot (m x) (directorCurl g x)-dot (g x) (directorCurl m x) := by
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,rate]
    simp [directorCurl,cross_apply,dot,jac,pd,Fin.sum_univ_three]; ring
  change (jac (fun y => crossProduct (g y) (m y)) x).trace=0
  rw [div,curl,director_curl_decomposition dm unit acc]
  have rev : dot (g x) (m x)=0 := by simpa only [dot,mul_comm] using perp
  have cg := (director_frame_metric unit.self_of_nhds perp).2.1
  change dotProduct _ 0 - dotProduct (g x) (_ - q • crossProduct (g x) (m x))=0
  simp [dotProduct_sub,dotProduct_smul,show dotProduct (g x) (m x)=0 from rev,
    show dotProduct (g x) (crossProduct (g x) (m x))=0 from cg]

end
end Ericksen.Variable
