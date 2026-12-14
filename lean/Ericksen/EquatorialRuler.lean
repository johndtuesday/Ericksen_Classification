import Ericksen.ArbitraryRulerDivergence
import Ericksen.NonprincipalTranslation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes

/-- Every unit Cartesian mark lies at the same equatorial label in some
orientation-preserving orthogonal ruler. This includes either physical spin pole. -/
theorem equatorial_ruler_at_unit (x : V) (unit : dot x x=1) :
    ∃ U : Mat, U.transpose*U=1 ∧ U.det=1 ∧ regularShellMark 0 U (Real.pi/2,0)=x := by
  have nz : x≠0 := by rintro rfl; simp [dot] at unit
  obtain ⟨p,n,pos,axis⟩ := OrbitPair.align_source_axis x nz
  let k : V := basisVector 2
  have uu : dotProduct (p.Q.mulVec k) (p.Q.mulVec k)=1 := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,p.unit,one_mulVec]
    simp [k,basisVector,dotProduct]
  have len : n=1 := by
    change dotProduct x x=1 at unit
    rw [←axis,smul_dotProduct,dotProduct_smul] at unit
    change n*(n*dotProduct (p.Q.mulVec k) (p.Q.mulVec k))=1 at unit
    rw [uu,mul_one] at unit; nlinarith only [pos,unit]
  rw [len,one_smul] at axis
  let P : Mat := !![0,1,0;0,0,1;1,0,0]
  have op : P.transpose*P=1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P,mul_apply,Fin.sum_univ_three,transpose_apply,one_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have dp : P.det=1 := by norm_num [P,det_fin_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  refine ⟨p.Q*P,?_,by rw [det_mul,p.proper,dp,mul_one],?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc p.Q.transpose,p.unit,one_mul,op]
  · change 0 + (1:ℝ) • (p.Q*P).mulVec (polarDirections (Real.pi/2) 0 0)=x
    rw [one_smul,zero_add,← mulVec_mulVec]
    have dir : P.mulVec (polarDirections (Real.pi/2) 0 0)=basisVector 2 := by
      ext i; fin_cases i <;> norm_num [P,polarDirections,mulVec,dotProduct,basisVector,Fin.sum_univ_three,transpose_apply,one_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> split <;> first | rfl | contradiction | omega
    rw [dir,axis]

end
end Ericksen.Plane.Dilation
