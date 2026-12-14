import Ericksen.AlignedTangent

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame

private def mirror : Mat:=Matrix.diagonal (![1,-1,1] : V)
private def reverseAngle (z : V) : V:=![z 0,-z 1,z 2]

private theorem mirrored_cylinder (r θ z : ℝ) : mirror.mulVec (cyl r θ z)=cyl r (-θ) z := by
  funext i; fin_cases i <;> simp [mirror,mulVec,dotProduct,Fin.sum_univ_three,Matrix.diagonal,cyl]

private def reflected (g : Motion) : Motion where
  Q:=g.Q*mirror
  orthogonal:=by
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc g.Q.transpose,g.orthogonal,one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mirror,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal,one_apply]
  offset:=g.offset

private theorem reflected_act (g : Motion) (r θ z : ℝ) :
    (reflected g).act (cyl r θ z)=g.act (cyl r (-θ) z) := by
  simp only [Motion.act,reflected,←mulVec_mulVec,mirrored_cylinder]

private theorem reflected_axis (g : Motion) :
    (reflected g).Q.mulVec (basisVector 2)=g.Q.mulVec (basisVector 2) := by
  rw [reflected,←mulVec_mulVec]
  apply congrArg g.Q.mulVec
  funext i; fin_cases i <;> simp [mirror,mulVec,dotProduct,basisVector,Fin.sum_univ_three,Matrix.diagonal]

/-- Choose the material orientation of the angular label without changing the
physical F5 germ or either prescribed translation. -/
theorem positive_cylinder_orientation {c u v} (m : AlignedCylinder c u v) :
    ∃ m' : AlignedCylinder c u v,0<m'.g.Q.det := by
  by_cases sign : 0<m.g.Q.det
  · exact ⟨m,sign⟩
  have det : m.g.Q.det≠0 := by
    have eq:=congrArg Matrix.det m.g.orthogonal
    rw [det_mul,det_transpose,det_one] at eq
    intro h; simp [h] at eq
  have cont : Continuous reverseAngle:=continuous_pi fun i => by
    fin_cases i; exact continuous_apply 0; exact (continuous_apply 1).neg; exact continuous_apply 2
  have same : reverseAngle (reverseAngle m.o)=m.o:=by funext i; fin_cases i <;> simp [reverseAngle]
  have back : Tendsto reverseAngle (𝓝 (reverseAngle m.o)) (𝓝 m.o) := by simpa only [same] using cont.continuousAt (x:=reverseAngle m.o) |>.tendsto
  let k : MarkedCylinder c := {m.toMarkedCylinder with
    K:=-m.K, g:=reflected m.g, h:=reflected m.h, o:=reverseAngle m.o, regular:=m.regular,
    mark:=by simpa [reverseAngle,reflected_act] using m.mark
    row:=by
      filter_upwards [back.eventually m.row] with z eq
      simp only [reflected_act]
      have angle : -(m.M*z 1+ -m.K*Real.log (z 0/m.R))=m.M*(-z 1)+m.K*Real.log (z 0/m.R):=by ring
      rw [angle]; exact eq }
  refine ⟨⟨k,m.σ,m.speed_positive,?_,?_,?_⟩,?_⟩
  · simpa only [k,reflected_axis] using m.material
  · simpa only [k,reflected_axis] using m.spatial
  · simpa [k] using m.nonaffine
  · change 0<(m.g.Q*mirror).det
    have md : mirror.det= -1:=by simp [mirror,det_diagonal,Fin.prod_univ_three]
    rw [det_mul,md,mul_neg_one]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt sign) det)

end
end Ericksen.Plane
