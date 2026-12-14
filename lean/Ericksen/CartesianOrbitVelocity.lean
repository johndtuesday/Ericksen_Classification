import Ericksen.CartesianStressFrame

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Unit angular velocity in the fixed Cartesian coordinates at the marked orbit. -/
def orbitArrow (z : V) : V := ![-z 1,1+z 0,0]

/-- The source rotation acts on the radial and angular ruler vectors by its
angular speed and annihilates the signed axial vector. -/
theorem ruler_rotation_columns {d : V} (f : BasedFrame d) (s : Generator 0) {r : ℝ}
    (hr : r≠0) (ns : s.spin≠0) (pure : dot s.spin s.translation=0) :
    let ω := Real.sqrt (dot s.spin s.spin)
    let D : Mat := physicalDirections f s r
    s.rotation (D 0)=ω • D 1 ∧ s.rotation (D 1)= -ω • D 0 ∧ s.rotation (D 2)=0 := by
  intro ω D
  let Y := s.field f.chart.base.coords
  let G := dot s.spin s.spin
  have sg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have sq : ω^2=G := Real.sq_sqrt sg.le
  have nw : ω≠0 := (Real.sqrt_pos.mpr sg).ne'
  have perp : dotProduct s.spin Y=0 := by
    simp [Y,Generator.field,s.rotation_eq_cross,show dotProduct s.spin s.translation=0 from pure]
  have dd : s.rotation (s.rotation Y)= -G • Y := by
    have triple : s.rotation (s.rotation Y)=dot s.spin Y • s.spin-G • Y := by
      simp only [s.rotation_eq_cross]; funext i; fin_cases i <;> simp [crossProduct,dot,G,Fin.sum_univ_three] <;> ring
    rw [triple,show dot s.spin Y=0 from perp,zero_smul,zero_sub,neg_smul]
  have rad : D 0=((-G⁻¹)*r⁻¹) • s.rotation Y := by
    simp [D,physicalDirections,sourceMeridianDirection,G,Y,smul_smul]
  have ang : D 1=ω⁻¹ • r⁻¹ • Y := rfl
  refine ⟨?_,?_,?_⟩
  · rw [rad,ang,map_smul,dd,smul_smul,smul_smul,smul_smul]
    congr 1; field_simp [sg.ne',nw,hr]
  · rw [ang,rad,map_smul,map_smul,smul_smul,smul_smul]
    congr 1; rw [←sq]; field_simp [nw,hr]; ring
  · simp [D,physicalDirections,sourceMeridianDirection,s.rotation_eq_cross]

/-- The complete affine physical velocity in the fixed ruler depends only on
the coordinate z and the marked speed rω, for either choice of axial sign. -/
theorem physical_orbit_arrow {d : V} (f : BasedFrame d) (s : Generator 0) {r : ℝ}
    (hr : r≠0) (ns : s.spin≠0) (pure : dot s.spin s.translation=0) (z : V) :
    let D : Mat := physicalDirections f s r
    let ω := Real.sqrt (dot s.spin s.spin)
    s.field (rulerPoint f.chart.base.coords r D z)=(ω*r) • Cartesian.linear D.transpose (orbitArrow z) := by
  intro D ω
  have cols := ruler_rotation_columns f s hr ns pure
  have L (v : V) : Cartesian.linear D.transpose v =
      v 0 • D 0+v 1 • D 1+v 2 • D 2 := by
    ext i; simp [Cartesian.linear_apply,mulVec,dotProduct,Fin.sum_univ_three]; ring
  have base : (ω*r) • D 1=s.field f.chart.base.coords := by
    have nw : Real.sqrt (dot s.spin s.spin)≠0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i)) (fun e => ns (dotProduct_self_eq_zero.mp e.symm)))).ne'
    change _ • ((Real.sqrt _)⁻¹ • r⁻¹ • _)=_
    simp [ω,smul_smul,nw,hr,mul_assoc,mul_left_comm,mul_comm]
  have add (v : V) : s.field (f.chart.base.coords+v)=s.field f.chart.base.coords+s.rotation v := by
    simp [Generator.field]; abel
  rw [rulerPoint,add,←base,L,L,map_smul,map_add,map_add,map_smul,map_smul,map_smul,cols.1,cols.2.1,cols.2.2]
  ext i; simp [orbitArrow,Pi.smul_apply,smul_eq_mul,ω,D]; ring

end
end Ericksen.Plane.CylinderModes
