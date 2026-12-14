import Ericksen.PrincipalCubicReadings
import Ericksen.CartesianPrincipalFrames
import Ericksen.SimpleInvariantDifferentials

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- In any orthogonal principal frame the six original pressure germs
imply the exact complex centered equation of Theorem 9.4. The determinant
constraint is needed at the mark only. -/
theorem six_pressures_principal_equations {c:Chart} {z:V} (hz:z∈c.target) {Q:Mat} {d:V}
    (orth:Q.transpose*Q=1) (diag:BlockStress.conjugate Q (spatialB c z)=Matrix.diagonal d)
    (volume:(spatialB c z).det=1) {p:Fin 6→V→ℝ}
    (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) z) :
    let S:=Q.mulVec (invariantGradient (fun y=>tracePair (spatialB c y) 0) z)
    let T:=Q.mulVec (invariantGradient (fun y=>tracePair (spatialB c y) 1) z)
    ∀ i j:Fin 3,((d j:ℂ)-d i)*(1+Complex.I/((d i:ℂ)*d j))*complexReading S T i*complexReading S T j=0 := by
  let B:=spatialB c z
  obtain ⟨r,m⟩:=physical_centered_cubic_rows hz bal
  have sy (M:Mat) (s:M.transpose=M):(BlockStress.conjugate Q M).transpose=BlockStress.conjugate Q M:=by
    simp [BlockStress.conjugate,transpose_mul,s,Matrix.mul_assoc]
  have r':=sy _ r;have m':=sy _ m
  have rec:=reciprocal_principal_frame orth diag volume
  have neg:BlockStress.conjugate Q (-B.adjugate)= -BlockStress.conjugate Q B.adjugate:=by simp [BlockStress.conjugate]
  rw [cubic_row_change_of_frame Q orth,diag,rec] at r'
  rw [cubic_row_change_of_frame Q orth,neg,diag,rec] at m'
  have nz:∀ i,d i≠0:=by
    have h:=congrArg Matrix.det diag
    simp only [BlockStress.conjugate,det_mul,det_transpose,volume,mul_one,BlockStress.det_square Q orth,det_diagonal] at h
    intro i di;have bad:=Finset.prod_eq_zero (f:=d) (Finset.mem_univ i) di;rw [bad] at h;exact one_ne_zero h
  exact principal_complex_cubic nz r' m'

/-- From the six pressures alone the two measured spatial strain gradients
belong to one real eigenspace. No eigenbasis, spectral multiplicity, or
nonzero invariant gradient is required as input. -/
theorem six_pressures_common_principal_space {c:Chart} {z:V} (hz:z∈c.target) (volume:(spatialB c z).det=1)
    {p:Fin 6→V→ℝ} (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) z) :
    let B:=spatialB c z;let G:=fun i=>invariantGradient (fun y=>tracePair (spatialB c y) i) z
    ∃ a:ℝ,B.mulVec (G 0)=a • G 0 ∧ B.mulVec (G 1)=a • G 1 := by
  intro B G
  have sym:B.transpose=B:=by simp [B,spatialB,transpose_mul]
  obtain ⟨Q,d,orth,diag⟩:=cartesian_principal_frame B sym
  have test:=six_pressures_principal_equations hz orth diag volume bal
  obtain ⟨k,zeros⟩:=cubic_test_common_eigenspace _ _ _ test
  have unit:IsUnit Q:=(isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr (by intro h;have a:=BlockStress.det_square Q orth;simp [h] at a))
  have eq (v:V) (h:∀ i,d i≠d k → Q.mulVec v i=0):B.mulVec v=d k • v:=by
    apply mulVec_injective_iff_isUnit.mpr unit
    have core:(BlockStress.conjugate Q B).mulVec (Q.mulVec v)=Q.mulVec (B.mulVec v):=by
      simp only [BlockStress.conjugate,mulVec_mulVec,Matrix.mul_assoc,orth,mul_one]
    rw [←core,diag,mulVec_smul];ext i;rw [mulVec_diagonal]
    change d i*Q.mulVec v i=d k*Q.mulVec v i
    by_cases same:d i=d k
    · rw [same]
    · rw [h i same,mul_zero,mul_zero]
  exact ⟨_,eq _ (fun i hi=>(zeros i hi).1),eq _ (fun i hi=>(zeros i hi).2)⟩
end
end Ericksen.Variable
