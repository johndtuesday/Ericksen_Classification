import Ericksen.SectionScrewGram

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior

/-- The normalized tangential row has exactly zero axial component at
every point. Its centripetal derivative gives the outward offset using the
actual material radius and screw axis, independently of axial pitch. -/
theorem screw_physical_directions (s : Generator 0) (ns : s.spin≠0) {c x : V} {δ : ℝ}
    (axis : s.rotation (s.field c)=0) (pd : 0<δ) :
    let u := screwTangentialVelocity s x δ
    dot s.spin u=0 ∧ δ • screwBasis s u 0=foot s.spin (x-c) ∧
      screwBasis s u 1=(Real.sqrt (dot s.spin s.spin))⁻¹ • u ∧
      screwBasis s u 2=unitDirection s.spin := by
  intro u
  let G := dot s.spin s.spin
  have ng : G≠0 := fun e => ns (dotProduct_self_eq_zero.mp e)
  have drift : s.rotation (screwAxialDrift s)=0 := by
    rw [screwAxialDrift,map_smul,s.rotation_eq_cross,cross_self,smul_zero]
  have normal : dot s.spin u=0 := by
    change dotProduct s.spin (δ⁻¹ • (s.field x-(dot s.spin s.translation/G) • s.spin))=0
    rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,Generator.field,zero_smul,zero_add,dotProduct_add,
      s.rotation_eq_cross,dot_self_cross,zero_add]
    change δ⁻¹*(dot s.spin s.translation-(dot s.spin s.translation/G)*G)=0
    rw [div_mul_cancel₀ _ ng,sub_self,mul_zero]
  refine ⟨normal,?_,rfl,rfl⟩
  change δ • ((-G⁻¹) • s.rotation (δ⁻¹ • (s.field x-screwAxialDrift s)))=_
  rw [map_smul,map_sub,drift,sub_zero,centripetal_vector s c x ns axis]
  change δ • ((-G⁻¹) • (δ⁻¹ • ((-G) • _)))=_
  simp only [smul_smul]
  rw [show δ*((-G⁻¹)*(δ⁻¹*(-G)))=1 by field_simp [pd.ne',ng],one_smul]

/-- Any drift-free velocity perpendicular to the spin whose Cartesian
squared length is the angular speed squared gives three orthonormal rows
in the material screw basis. -/
theorem screw_basis_orthonormal (s : Generator 0) (ns : s.spin≠0) (u : V)
    (orth : dot s.spin u=0) (len : dot u u=dot s.spin s.spin) :
    gram (screwBasis s u) (fun _ => 1) := by
  let G := dot s.spin s.spin
  let a := Real.sqrt G
  have pg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have pa : 0<a := Real.sqrt_pos.mpr pg
  have aa : a^2=G := Real.sq_sqrt pg.le
  let R := s.rotation u
  have rr : dot R R=G^2 := by rw [rotation_square,len,orth]; simp [G,sq]
  have ru : dot R u=0 := by change dotProduct (s.rotation u) u=0; rw [s.rotation_eq_cross,dotProduct_comm,dot_cross_self]
  have rs : dot R s.spin=0 := by change dotProduct (s.rotation u) s.spin=0; rw [s.rotation_eq_cross,dotProduct_comm,dot_self_cross]
  have ur : dot u R=0 := (dotProduct_comm _ _).trans ru
  have sr : dot s.spin R=0 := (dotProduct_comm _ _).trans rs
  have us : dot u s.spin=0 := (dotProduct_comm _ _).trans orth
  have dd (a b : ℝ) (v w : V) : dot (a • v) (b • w)=a*(b*dot v w) := by
    change dotProduct (a • v) (b • w)=_
    rw [smul_dotProduct,dotProduct_smul]; rfl
  intro i j
  change dot ((![(-G⁻¹) • R,a⁻¹ • u,a⁻¹ • s.spin] : Mat) i) ((![(-G⁻¹) • R,a⁻¹ • u,a⁻¹ • s.spin] : Mat) j)=_
  fin_cases i <;> fin_cases j <;>
    simp [-neg_smul,dd,rr,ru,rs,ur,sr,us,orth,len,show dot s.spin s.spin=G from rfl,pg.ne',pa.ne'] <;>
    field_simp [pg.ne',pa.ne'] <;> nlinarith only [aa]

/-- At each strictly positive measured material radius, the true drift-free
radial, tangential and axial directions of the original screw are
orthonormal. The radial row scales back to the actual material offset. -/
theorem physical_screw_orthonormal (s : Generator 0) (ns : s.spin≠0) {c x : V} {δ : ℝ}
    (axis : s.rotation (s.field c)=0) (pd : 0<δ) (rad : orbitRadiusSq s c x=δ^2) :
    let B := screwBasis s (screwTangentialVelocity s x δ)
    gram B (fun _ => 1) ∧ δ • B 0=foot s.spin (x-c) := by
  intro B
  let u := screwTangentialVelocity s x δ
  let G := dot s.spin s.spin
  have ng : G≠0 := fun e => ns (dotProduct_self_eq_zero.mp e)
  obtain ⟨normal,offset,_,_⟩ := screw_physical_directions s ns axis pd
  refine ⟨screw_basis_orthonormal s ns u normal ?_,offset⟩
  have f2 : dot (foot s.spin (x-c)) (foot s.spin (x-c))=δ^2 := rad
  rw [←offset] at f2
  change dotProduct (δ • ((-G⁻¹) • s.rotation u)) (δ • ((-G⁻¹) • s.rotation u))=δ^2 at f2
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul] at f2
  have alg := rotation_square s u
  rw [normal,zero_pow (by decide : 2≠0),sub_zero] at alg
  change dotProduct (s.rotation u) (s.rotation u)=G*dot u u at alg
  rw [alg] at f2
  field_simp [ng,pd.ne'] at f2
  change dot u u=G
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 pd.ne') ng)
  linear_combination f2

end
end Ericksen.Plane.CylinderModes
