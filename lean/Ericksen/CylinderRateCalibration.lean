import Ericksen.LocalPureRotationDimension

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian Compatibility

/-- In a centered cylinder pose the third spin component records the
entire squared angular speed, including an orientation-reversing pose. -/
theorem centered_pose_spin_square (g : Motion) (s : Generator 0)
    (center : cylinderCentered (cylinderPoseSpin g s) (cylinderPoseShift g s)) :
    (cylinderPoseSpin g s 2)^2=dot s.spin s.spin := by
  obtain ⟨h0,h1,_,_⟩ := center
  simpa [dot,dotProduct,Fin.sum_univ_three,h0,h1,sq] using cylinder_pose_spin_norm g s

/-- A centered pure rotation has no axial drift in the actual cylinder
pose. Its squared speed is the original squared spin times the posed radius squared. -/
theorem centered_pose_pure_speed (g : Motion) (s : Generator 0) (ns : s.spin≠0)
    (pure : dot s.spin s.translation=0)
    (center : cylinderCentered (cylinderPoseSpin g s) (cylinderPoseShift g s)) (r θ z : ℝ) :
    speedSq s (g.act (cyl r θ z))=dot s.spin s.spin*r^2 := by
  let Q := g.Q.transpose
  let w := cylinderPoseSpin g s
  let v := cylinderPoseShift g s
  have iso (u a : V) : dot (Q.mulVec u) (Q.mulVec a)=dot u a := by
    change dotProduct _ _=_
    rw [dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,
      show Q.transpose*Q=1 by simpa [Q] using mul_eq_one_comm.mp g.orthogonal,one_mulVec,dotProduct_comm]; rfl
  have norm := centered_pose_spin_square g s center
  have nz : w 2≠0 := by
    intro h
    exact ns (dotProduct_self_eq_zero.mp (by change dot s.spin s.spin=0; rw [←norm]; change w 2^2=0;rw [h]; norm_num))
  have sv : dotProduct w v=0 := by
    change dotProduct (_ • Q.mulVec s.spin) (Q.mulVec (s.field g.offset))=0
    rw [smul_dotProduct,show dotProduct (Q.mulVec s.spin) (Q.mulVec (s.field g.offset))=_
      from iso s.spin (s.field g.offset)]
    have orth : dotProduct s.spin (s.field g.offset)=0 := by
      simp [Generator.field,s.rotation_eq_cross,show dotProduct s.spin s.translation=0 from pure]
    rw [show dot s.spin (s.field g.offset)=0 from orth,smul_zero]
  obtain ⟨h0,h1,a0,a1⟩ := center
  change w 0=0 at h0;change w 1=0 at h1;change v 0=0 at a0;change v 1=0 at a1
  have a2 : v 2=0 := (mul_eq_zero.mp (by simpa [dotProduct,Fin.sum_univ_three,h0,h1] using sv : w 2*v 2=0)).resolve_left nz
  let u := s.field (g.act (cyl r θ z))
  change dot u u=_
  rw [←iso u u,←norm]
  have value : Q.mulVec u=crossProduct w (cyl r θ z)+v := cylinder_pose_field g s _
  rw [value]; change dot _ _=w 2^2*r^2
  simp [dot,dotProduct,Fin.sum_univ_three,crossProduct,cyl,h0,h1,a0,a1,a2]
  linear_combination (w 2*r)^2*Real.sin_sq_add_cos_sq θ

/-- The absolute cylinder winding is the ratio of the two physical
angular speeds for a simple-spectrum marked cylinder. -/
theorem marked_cylinder_rate_ratio {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) (ns : s.spin≠0) (inj : Function.Injective d) (push : forwardMatch f s t) :
    |m.M|=Real.sqrt (dot t.spin t.spin)/Real.sqrt (dot s.spin s.spin) := by
  have nonaff := simple_cylinder_nonaffine_parameters f m inj
  obtain ⟨src,tgt⟩ := marked_cylinder_centers_fields m s t nonaff push
  have nsq := centered_pose_spin_square m.g s src
  have tsq := centered_pose_spin_square m.h t tgt
  have eq := marked_cylinder_angular_speeds m s t nonaff push
  have nz : 0<dot s.spin s.spin := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  apply (eq_div_iff (Real.sqrt_pos.mpr nz).ne').mpr
  rw [←nsq,←tsq,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,eq,abs_mul]

/-- The physical angular diagonal is the cylinder angular scale measured
on the two actual pure speeds. In particular its value is independent of
the choice of orientation of either cylinder pose. -/
theorem measured_cylinder_angular_diagonal {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) {r : ℝ} (pr : 0<r) (ns : s.spin≠0) (nt : t.spin≠0)
    (sp : dot s.spin s.translation=0) (tp : dot t.spin t.translation=0) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin) :
    cylindricalMatrix d (dot s.spin s.spin) (normMark f t r) 1 1=m.A^2*m.M^2 := by
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let B := cylindricalMatrix d G (normMark f t r) 1 1
  have Gpos : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  obtain ⟨src,tgt⟩ := marked_cylinder_centers_fields m s t (simple_cylinder_nonaffine_parameters f m inj) push
  have rs := centered_pose_pure_speed m.g s ns sp src (m.o 0) (m.o 1) (m.o 2)
  rw [m.mark,rad] at rs
  have rr : r^2=m.o 0^2 := by
    apply mul_right_cancel₀ Gpos.ne'
    exact rs.trans (mul_comm ..)
  let θ := m.M*m.o 1+m.K*Real.log (m.o 0/m.R)
  have base := m.row.self_of_nhds
  rw [m.mark] at base
  have target : f.point=m.h.act (cyl (m.A*m.o 0) θ (m.E*m.o 2)) := base
  have rt := centered_pose_pure_speed m.h t nt tp tgt (m.A*m.o 0) θ (m.E*m.o 2)
  rw [←target] at rt
  have energy := physical_speed_reading f s t pr ns pos inj push
  change G*r^2*B=_ at energy
  rw [rt,mul_pow,←rr] at energy
  have ratio : H=m.M^2*G := by
    dsimp only [H,G]
    rw [←centered_pose_spin_square m.h t tgt,marked_cylinder_angular_speeds m s t (simple_cylinder_nonaffine_parameters f m inj) push,
      mul_pow,centered_pose_spin_square m.g s src]
  change _=H*(m.A^2*r^2) at energy
  rw [ratio] at energy
  apply mul_left_cancel₀ (mul_ne_zero Gpos.ne' (pow_ne_zero 2 pr.ne'))
  change G*r^2*B=G*r^2*(m.A^2*m.M^2)
  rw [energy]; ring

end
end Ericksen.Plane.CylinderModes
