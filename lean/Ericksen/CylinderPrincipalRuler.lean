import Ericksen.CylinderStrainJetTransport
import Ericksen.CylinderQuotientRecovery

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- The normalized source directions form an orthonormal cylindrical ruler at
the physical radius of a pure rotation. The axial sign is the actual material ruler sign. -/
theorem physical_directions_gram {d : V} (f : BasedFrame d) (s : Generator 0) {r : ℝ}
    (pr : 0<r) (ns : s.spin≠0) (pure : dot s.spin s.translation=0) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (radius : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin) :
    gram (physicalDirections f s r) (fun _ => 1) := by
  let w := s.spin
  let u := s.field f.chart.base.coords
  let G := dotProduct w w
  let σ := signedRulerVolume (radiusRulers f r 0).2.2.1
  have positive : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
    (fun eq => ns (dotProduct_self_eq_zero.mp eq.symm))
  have nr := pr.ne'
  have ng := positive.ne'
  have root := Real.sq_sqrt positive.le
  have nz := (Real.sqrt_pos.mpr positive).ne'
  have wu : dotProduct w u=0 := by
    simp [w,u,Generator.field,s.rotation_eq_cross,show dotProduct s.spin s.translation=0 from pure]
  have uw : dotProduct u w=0 := (dotProduct_comm ..).trans wu
  have uu : dotProduct u u=r^2*G := radius
  have sign : σ^2=1 := signed_ruler_volume_sq _ (radius_ruler_mark f pr pos inj).2.1.2.2.1
  have cu : dotProduct (crossProduct w u) u=0 := (dotProduct_comm ..).trans (dot_cross_self ..)
  have cw : dotProduct (crossProduct w u) w=0 := (dotProduct_comm ..).trans (dot_self_cross ..)
  have cc : dotProduct (crossProduct w u) (crossProduct w u)=G*(r^2*G) := by rw [cross_dot_cross,wu,uw,uu]; ring
  have coords : physicalDirections f s r =
      ![((-G⁻¹)*r⁻¹) • crossProduct w u,((Real.sqrt G)⁻¹*r⁻¹) • u,(σ*(Real.sqrt G)⁻¹) • w] := by
    funext i; fin_cases i <;> simp [physicalDirections,sourceMeridianDirection,s.rotation_eq_cross,G,σ,w,u,smul_smul] <;> rfl
  intro i j; change dotProduct (physicalDirections f s r i) (physicalDirections f s r j)=_
  rw [coords]
  fin_cases i <;> fin_cases j <;>
    simp [smul_dotProduct,dotProduct_smul,smul_eq_mul,cu,cw,wu,uw,cc,uu,show dotProduct w w=G from rfl] <;>
    field_simp [nr,ng,nz] <;> ring_nf
  all_goals simp [root,sign]

/-- The matrix of cylindrical directions in principal coordinates. Its columns
are the three signed material eigendirectors in the cylindrical ruler. -/
def directionMatrix (G : ℝ) (x : AugmentedIndex → ℝ) : Mat :=
  fun i j => eval x (basisPoly G i j)

/-- The relative tensor is the measured diagonal stretch matrix conjugated by
the recovered principal ruler. This algebraic identity is valid off the state locus as well. -/
theorem strain_factor (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) :
    (fun i j => stateStrain d G i j x : Mat)=BlockStress.conjugate (directionMatrix G x) (diagonal d) := by
  ext i j
  rw [BlockStress.conjugate,mul_apply]
  simp [stateStrain,strainPoly,mul_diagonal,directionMatrix,mul_comm,mul_left_comm]

/-- The measured matrix is orthogonal on the actual fixed-data locus. -/
theorem physical_direction_matrix {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    (directionMatrix G x).transpose*directionMatrix G x=1 := by
  obtain ⟨f,s,t,r,pr,ns,_,hg,_,pure,_,push,rad,_,_,rfl⟩ := mem
  subst G
  let A : Mat := (radiusRulers f r 0).2.2.1
  let D : Mat := physicalDirections f s r
  have ort {M : Mat} (u : gram M (fun _ => 1)) : M*M.transpose=1 := by
    ext i j; simpa only [mul_apply,transpose_apply,one_apply] using u i j
  have a := ort (M:=A) (radius_ruler_mark f pr pos inj).2.1.2.2.1
  have b := ort (M:=D) (physical_directions_gram f s pr ns pure pos inj rad)
  have eq : directionMatrix (dot s.spin s.spin) (normMark f t r)=D*A.transpose := by
    ext i j; rw [directionMatrix,material_basis_reading f s t pr pos inj push]
    change dotProduct (A j) (D i)=∑ n,D i n*A j n
    rw [dotProduct_comm]; rfl
  rw [eq,transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc D.transpose D,
    mul_eq_one_comm.mp b,one_mul,a]

end
end Ericksen.Plane.CylinderModes
