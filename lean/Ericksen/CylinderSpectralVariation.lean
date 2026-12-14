import Ericksen.CartesianCylinderTests

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Entrywise variation of a matrix-valued function in one ambient direction. -/
def matrixVariation (U : E → Mat) (p v : E) : Mat :=
  fun i j => fderiv ℝ (fun x => U x i j) p v

private theorem weighted_entry (A B : Mat) (d : V) (i j : Fin 3) :
    (A*diagonal d*B.transpose) i j=∑ k,A i k*d k*B j k := by
  rw [mul_apply]; simp only [mul_diagonal,transpose_apply]

/-- Variation of one weighted row Gram. Both occurrences of the moving
frame contribute; the diagonal spectrum is fixed. -/
theorem weighted_gram_variation (U : E → Mat) (d : V) (p v : E)
    (reg : ∀ i j,DifferentiableAt ℝ (fun x => U x i j) p) :
    matrixVariation (fun x => BlockStress.conjugate (U x) (diagonal d)) p v =
      matrixVariation U p v*diagonal d*(U p).transpose+
      U p*diagonal d*(matrixVariation U p v).transpose := by
  ext i j
  simp only [matrixVariation,BlockStress.conjugate,weighted_entry,add_apply,
    fderiv_sum (fun k _ => ((reg i k).mul_const _).mul (reg j k)),ContinuousLinearMap.sum_apply,
    fderiv_mul ((reg _ _).mul_const _) (reg _ _),fderiv_mul_const (reg _ _),
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_eq_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  ring

/-- Differentiation of the orthogonality identity on the actual locus forces
the infinitesimal rotation in the marked cylindrical coordinates to be skew. -/
theorem physical_frame_skew {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p v} (hv : v∈idealTangent (actualLocus d G H k l) p) :
    let Q := directionMatrix G p
    let W := matrixVariation (directionMatrix G) p v * Q.transpose
    W+W.transpose=0 := by
  intro Q W
  let U := directionMatrix G
  have a (i j : Fin 3) (x) : AnalyticAt ℝ (fun y => U y i j) x := scalar_poly_analytic _ _
  let B := fun x => BlockStress.conjugate (U x) (diagonal (fun _ => (1:ℝ)))
  have h : matrixVariation B p v=0 := by
    ext i j
    have an : AnalyticAt ℝ (fun x => B x i j) p := by
      simp only [B,BlockStress.conjugate,weighted_entry]
      exact Finset.univ.analyticAt_sum fun k _ => ((a i k _).mul analyticAt_const).mul (a j k _)
    have eq : (fun x => B x i j) =ᶠ[𝓝[actualLocus d G H k l] p] fun _ => (1:Mat) i j := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have ort := mul_eq_one_comm.mp (physical_direction_matrix pos inj hx)
      simpa [B,U,BlockStress.conjugate,diagonal_one] using congrArg (fun N : Mat => N i j) ort
    simpa [matrixVariation] using scalar_tangent_identity hv an analyticAt_const eq
  rw [show B=_ from rfl,weighted_gram_variation U _ p v (fun i j => (a i j _).differentiableAt)] at h
  simpa [W,Q,U,diagonal_one,transpose_mul] using h

/-- The measured matrix, with the matrix multiplication convention fixed. -/
def cylindricalMatrix (d : V) (G : ℝ) (p : AugmentedIndex → ℝ) : Mat := tensorValue d G p

/-- At an actual fixed-data mark every zeroth-order strain variation on the
full ideal tangent is a commutator with a real skew matrix. -/
theorem physical_strain_commutator {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p v} (mem : p∈actualLocus d G H k l) (hv : v∈idealTangent (actualLocus d G H k l) p) :
    ∃ W : Mat, W+W.transpose=0 ∧ matrixVariation (tensorValue d G) p v=
      W*cylindricalMatrix d G p-cylindricalMatrix d G p*W := by
  let Q := directionMatrix G p
  let L := matrixVariation (directionMatrix G) p v
  let W := L*Q.transpose
  have ort : Q.transpose*Q=1 := physical_direction_matrix pos inj mem
  have skew : W+W.transpose=0 := physical_frame_skew pos inj hv
  have neg : W.transpose= -W := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact skew)
  refine ⟨W,skew,?_⟩
  change matrixVariation (cylindricalMatrix d G) p v=_
  have same : cylindricalMatrix d G=fun x => BlockStress.conjugate (directionMatrix G x) (diagonal d) :=
    funext (strain_factor _ _)
  rw [same,weighted_gram_variation (directionMatrix G) d p v (fun i j => (scalar_poly_analytic _ _).differentiableAt)]
  change L*diagonal d*Q.transpose + Q*diagonal d*L.transpose =
    W*(Q*diagonal d*Q.transpose)-(Q*diagonal d*Q.transpose)*W
  rw [sub_eq_add_neg,←Matrix.mul_neg,←neg]
  congr 1
  · simp only [W,Matrix.mul_assoc,←Matrix.mul_assoc Q.transpose Q,ort,one_mul]
  · simp only [W,transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc Q.transpose Q,ort,one_mul]

/-- The cylindrical block has radial and angular diagonal entries a and b,
shear h, and axial squared stretch c. -/
def mixedStrainBlock (a b h c : ℝ) : Mat := !![a,h,0;h,b,0;0,0,c]

/-- A skew commutator with the mixed block has only three independent
entries. The shear multiplier is retained to avoid division. -/
theorem block_commutator_entries (a b h c : ℝ) (W : Mat) (skew : W+W.transpose=0) :
    let X := W*mixedStrainBlock a b h c-mixedStrainBlock a b h c*W
    X.transpose=X ∧ X 2 2=0 ∧ X 0 0= -X 1 1 ∧ 2*h*X 0 1=(a-b)*X 1 1 := by
  intro X
  have neg : W.transpose= -W := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact skew)
  have ss : (mixedStrainBlock a b h c).transpose=mixedStrainBlock a b h c := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have sk (i j : Fin 3) : W i j+W j i=0 := congrArg (fun N : Mat => N i j) skew
  have dg (i : Fin 3) : W i i=0 := by linarith [sk i i]
  have pair : W 1 0= -W 0 1 := by linarith [sk 1 0]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [X,transpose_sub,transpose_mul,ss,neg,Matrix.neg_mul,Matrix.mul_neg]; abel
  all_goals simp [X,mixedStrainBlock,mul_apply,vecMul,dotProduct,Fin.sum_univ_three,dg,pair] <;> ring

/-- At a mixed physical cylinder, three measured strain values determine the
entire zeroth-order variation on the ideal tangent. -/
theorem physical_block_value_kernel {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {p v} (mem : p∈actualLocus d G H k l) (hv : v∈idealTangent (actualLocus d G H k l) p)
    (atBlock : cylindricalMatrix d G p=mixedStrainBlock a b h c) (mixed : h≠0)
    (angular : matrixVariation (tensorValue d G) p v 1 1=0)
    (az : matrixVariation (tensorValue d G) p v 1 2=0) (rz : matrixVariation (tensorValue d G) p v 0 2=0) :
    matrixVariation (tensorValue d G) p v=0 := by
  let X := matrixVariation (tensorValue d G) p v
  obtain ⟨W,skew,eq⟩ := physical_strain_commutator pos inj mem hv
  rw [atBlock] at eq
  obtain ⟨sym,zz,rr,xy⟩ := block_commutator_entries a b h c W skew
  rw [←eq] at sym zz rr xy
  have flat : X 0 1=0 := by
    rw [angular,mul_zero] at xy
    exact (mul_eq_zero.mp xy).resolve_left (mul_ne_zero (by norm_num) mixed)
  have mirror (i j : Fin 3) : X j i=X i j := congrArg (fun N : Mat => N i j) sym
  change X 1 1=0 at angular
  change X 1 2=0 at az
  change X 0 2=0 at rz
  change X 2 2=0 at zz
  change X 0 0= -X 1 1 at rr
  change X=0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rr,angular,zz,az,rz,flat,mirror 0 1,mirror 0 2,mirror 1 2]

end
end Ericksen.Plane.CylinderModes
