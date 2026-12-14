import Ericksen.MarkedRankTwoPatch

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The Cramer determinant is exactly the determinant of the two rows
printed in (B) wherever M is nonzero and realizes the reconstructed square. -/
theorem signed_rank_determinant (L K u s M : ℝ) (nm : M≠0) (h : M^2=shearSquare L K u s) :
    let A:=longitudinalShape L K u s
    let D:=transverseShape L K u s
    let ms:=shearS L K u s A M D
    (rankMatrix L K u s).det=
      (2*s*transverseS L K u s)*(-u*s*(longitudinalS L K u s+2*transverseS L K u s)-u*(A-D)-s/(2*u))-
      (-2*s*ms)*(2*u*M-u*s*ms) := by
  dsimp only
  simp [rankMatrix,det_fin_two,shearS,shearSquareS,←h]
  field_simp [nm];ring

/-- The rational (a,b/M) system at the two affine radial pressure constants
has the displayed solution for arbitrary regular invariant data. This is an
identity in u,s and the two traces, independent of a chosen affine sample. -/
theorem affine_pressure_solution (L K u s : ℝ) (nu : u≠0) (ns : s≠0) (nh : shearSquare L K u s≠0) :
    (rankMatrix L K u s).mulVec ![2*L-4*u-2*u*transverseShape L K u s,2*u]=
      rankRhs L K u s (2*L-6*u) (2*K-6/u) := by
  funext i;fin_cases i
  · simp [rankMatrix,rankRhs,Matrix.mulVec,dotProduct,Fin.sum_univ_two,shearSquareS,
      longitudinalU,longitudinalS,transverseU,transverseS,longitudinalShape,transverseShape]
    field_simp [nu,ns];ring
  · simp [rankMatrix,rankRhs,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    field_simp [nh,nu]
    unfold shearSquareU shearSquareS shearSquare longitudinalU longitudinalS transverseU transverseS longitudinalShape transverseShape
    field_simp [ns,nu];ring

/-- Where the rank determinant is nonzero, the two affine radial constants
force the unique Cramer readings (2L−4u−2uD,2u). -/
theorem affine_cramer_values (L K u s : ℝ) (nu : u≠0) (ns : s≠0) (nh : shearSquare L K u s≠0)
    (nd : (rankMatrix L K u s).det≠0) :
    rankSlopes L K u s (2*L-6*u) (2*K-6/u)=![2*L-4*u-2*u*transverseShape L K u s,2*u] := by
  let C:=rankMatrix L K u s
  let a:=2*L-4*u-2*u*transverseShape L K u s
  let k:=2*u
  let t:=rankRhs L K u s (2*L-6*u) (2*K-6/u)
  have eq:=affine_pressure_solution L K u s nu ns nh
  have row (i) : C i 0*a+C i 1*k=t i:=by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun eq i
  funext i;fin_cases i
  · change (t 0*C 1 1-C 0 1*t 1)/C.det=a
    apply (div_eq_iff nd).mpr;rw [←row 0,←row 1,det_fin_two];ring
  · change (C 0 0*t 1-t 0*C 1 0)/C.det=k
    apply (div_eq_iff nd).mpr;rw [←row 0,←row 1,det_fin_two];ring

/-- On any regular physical realization at zero pressure deviations the
longitudinal derivative is 2L−4u−2uD and the transverse derivative is 2uM.
Local affinity itself still requires rigidity of the remaining Gram jets. -/
theorem physical_affine_pressure_rates (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (L K : ℝ)
    (good : rankCoordinates T p r E∈regularRankValues L K)
    (realized : realizesRankSlopes T p r E L K (2*L) (2*K)) :
    let w:=rankCoordinates T p r E
    ∃ B : Mat,B.transpose*B=1 ∧ B 0=E 0 ∧ rankCoordinates T p r B=w ∧
      gradientSpeedRate (circleGram T p r B 0)=2*L-4*w.1-2*w.1*transverseShape L K w.1 w.2 ∧
      gradientSpeedRate (circleGram T p r B 1)=2*w.1*signedAngularShear (sphereGram T p r B) := by
  intro w
  obtain ⟨B,op,row,eq,_,_,_,a,b⟩:=realized
  have v:=affine_cramer_values L K w.1 w.2 good.1 good.2.1.ne' good.2.2.1 good.2.2.2
  refine ⟨B,op,row,eq,a.trans (congrFun v 0),?_⟩
  exact b.trans ((congrArg (fun z=>signedAngularShear (sphereGram T p r B)*z) (congrFun v 1)).trans (mul_comm ..))

end
end Ericksen.Plane.Dilation
