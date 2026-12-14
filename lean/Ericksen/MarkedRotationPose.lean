import Ericksen.LocalRotationSpeeds
import Ericksen.NonprincipalTranslation

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair

/-- An oriented orthonormal pair fixes a proper Cartesian frame. Its second
and third columns are the supplied tangential and axial vectors. -/
theorem rotation_frame_of_pair (v w : V) (hv : dotProduct v v=1) (hw : dotProduct w w=1)
    (orth : dotProduct v w=0) :
    ∃ Q : Mat,Q.transpose*Q=1 ∧ Q.det=1 ∧ Q.mulVec (basisVector 1)=v ∧ Q.mulVec (basisVector 2)=w := by
  let u := crossProduct v w
  let D : Mat := ![u,v,w]
  have vu : dotProduct v u=0 := dot_self_cross _ _
  have wu : dotProduct w u=0 := dot_cross_self _ _
  have wv : dotProduct w v=0 := (dotProduct_comm _ _).trans orth
  have uu : dotProduct u u=1 := by simp [u,cross_dot_cross,hv,hw,orth,wv]
  refine ⟨D.transpose,?_,?_,?_,?_⟩
  · rw [transpose_transpose]; ext i j
    change dotProduct (D i) (D j)= (1 : Mat) i j
    fin_cases i <;> fin_cases j <;> simp [D,uu,hv,hw,vu,wu,wv,orth,dotProduct_comm u v,dotProduct_comm u w,one_apply]
  · rw [det_transpose]; exact (triple_product_eq_det u v w).symm.trans uu
  · ext i; simp [D,mulVec,dotProduct,basisVector]
  · ext i; simp [D,mulVec,dotProduct,basisVector]

/-- Proper orthogonal changes of Cartesian coordinates preserve the cross product. -/
theorem proper_cross_image (Q : Mat) (unit : Q.transpose*Q=1) (proper : Q.det=1) (u v : V) :
    crossProduct (Q.mulVec u) (Q.mulVec v)=Q.mulVec (crossProduct u v) := by
  have law (x : V) := triple_volume Q x u v
  simp only [proper,one_mul,dot] at law
  have h (y : V) : dotProduct y (crossProduct (Q.mulVec u) (Q.mulVec v))=dotProduct y (Q.mulVec (crossProduct u v)) := by
    have e:=law (Q.transpose.mulVec y)
    rw [mulVec_mulVec,mul_eq_one_comm.mp unit,one_mulVec] at e
    rw [dotProduct_mulVec,←mulVec_transpose]; exact e
  ext i
  simpa [basisVector,dotProduct] using h (basisVector i)

/-- At an off-axis mark of a pure Euclidean rotation choose proper
Cartesian coordinates with the mark on the positive radial ray. -/
theorem pure_rotation_pose (s : Generator 0) (o : V) (spin : s.spin≠0)
    (pure : dot s.spin s.translation=0) (off : s.field o≠0) :
    ∃ (p : SourcePose) (n R : ℝ),0<n ∧ 0<R ∧ p.act (ray 0 R)=o ∧
      s.spin=n • p.Q.mulVec (basisVector 2) ∧
      ∀ x : V,s.field (p.act x)=n • p.Q.mulVec (angularGenerator.field x) := by
  let norm (v : V) := Real.sqrt (dotProduct v v)
  have nonneg (v : V) : 0≤dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have positive (v : V) (h : v≠0) : 0<norm v :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (nonneg _) (Ne.symm (fun e => h (dotProduct_self_eq_zero.mp e))))
  have unit (v : V) (h : v≠0) : dotProduct ((norm v)⁻¹ • v) ((norm v)⁻¹ • v)=1 := by
    have sq : (norm v)^2=dotProduct v v := Real.sq_sqrt (nonneg _)
    rw [smul_dotProduct,dotProduct_smul,←sq]; simp only [smul_eq_mul]; field_simp [(positive v h).ne']; ring
  let n:=norm s.spin
  let m:=norm (s.field o)
  have hn : 0<n:=positive _ spin
  have hm : 0<m:=positive _ off
  have orth : dotProduct (s.field o) s.spin=0 := by
    rw [dotProduct_comm]; simp only [Generator.field,zero_smul,zero_add,s.rotation_eq_cross,dotProduct_add,dot_self_cross,zero_add]; exact pure
  obtain ⟨Q,uq,dq,col,axis⟩:=rotation_frame_of_pair (m⁻¹ • s.field o) (n⁻¹ • s.spin) (unit _ off) (unit _ spin)
    (by rw [smul_dotProduct,dotProduct_smul,orth,smul_zero,smul_zero])
  let R:=m/n
  let p : SourcePose := ⟨Q,uq,dq,o-Q.mulVec (ray 0 R)⟩
  have mark : p.act (ray 0 R)=o := by dsimp [p,SourcePose.act]; abel
  have ax : s.spin=n • Q.mulVec (basisVector 2) := by rw [axis,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have ang (x : V) : angularGenerator.field x=crossProduct (basisVector 2) x := by
    rw [angular_model]; ext i; fin_cases i <;> simp [model,crossProduct,basisVector]
  have vel : angularGenerator.field (ray 0 R)=R • basisVector 1 := by
    rw [angular_model]; ext i; fin_cases i <;> simp [model,basisVector,ray]
  have sv : s.field o=n • Q.mulVec (angularGenerator.field (ray 0 R)) := by
    rw [vel,mulVec_smul,col,smul_smul,smul_smul]; have eq : n*R*m⁻¹=1 := by dsimp [R]; field_simp
    rw [eq,one_smul]
  refine ⟨p,n,R,hn,div_pos hm hn,mark,ax,fun x => ?_⟩
  have diff (y : V) : s.field (p.act y)-s.field o=crossProduct s.spin (p.act y-o) := by
    simp [Generator.field,s.rotation_eq_cross,map_sub]
  have pt : p.act x-o=Q.mulVec (x-ray 0 R) := by
    rw [mulVec_sub]; dsimp [SourcePose.act,p]; abel
  have e:=diff x
  rw [pt,ax,LinearMap.map_smul,LinearMap.smul_apply,proper_cross_image Q uq dq, map_sub,←ang,←ang,mulVec_sub,smul_sub,←sv] at e
  exact sub_left_inj.mp e

end
end Ericksen.Plane
