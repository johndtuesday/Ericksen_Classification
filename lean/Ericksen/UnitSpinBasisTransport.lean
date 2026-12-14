import Ericksen.ScrewCylindricalReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility

/-- Positive-radius polar displacement from the unit-radius mark in the
fixed material ruler, with cosine and sine in its first and second axes. -/
def unitPolarOffset (q : V) : V := F3.source q-basisVector 0

/-- The square of a pure spin on an arbitrary vector splits into axial
projection and the negative squared spin times that vector. -/
theorem spin_square_projection (s : Generator 0) (u : V) :
    s.rotation (s.rotation u)=dot s.spin u • s.spin-dot s.spin s.spin • u := by
  simp only [s.rotation_eq_cross]
  ext i; fin_cases i <;> simp [crossProduct,dot,Fin.sum_univ_three] <;> ring

/-- The original affine rotation field yields the exact velocity and its
rotation across an entire Cartesian polar displacement in the unit ruler.
This includes arbitrary longitudinal translations along the spin axis. -/
theorem unit_spin_offset_velocity (s : Generator 0) (x : V) (ns : s.spin≠0)
    (pure : dot s.spin s.translation=0) (q : V) :
    let u := s.field x
    let ω := Real.sqrt (dot s.spin s.spin)
    let D := screwBasis s u
    let v := s.field (rulerPoint x 1 D (unitPolarOffset q))
    v=q 0 • (Real.cos (q 1) • u + (Real.sin (q 1)/ω) • s.rotation u) ∧
    s.rotation v=q 0 • (Real.cos (q 1) • s.rotation u - (Real.sin (q 1)*ω) • u) := by
  intro u ω D v
  let G := dot s.spin s.spin
  have pG : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have root : ω^2=G := Real.sq_sqrt pG.le
  have nw : ω≠0 := (Real.sqrt_pos.mpr pG).ne'
  have orth : dot s.spin u=0 := by
    change dotProduct s.spin (s.field x)=0
    simp [Generator.field,s.rotation_eq_cross,show dotProduct s.spin s.translation=0 from pure]
  have square : s.rotation (s.rotation u)=(-G) • u := by rw [spin_square_projection,orth,zero_smul,zero_sub,neg_smul]
  have spin : s.rotation s.spin=0 := by rw [s.rotation_eq_cross,cross_self]
  have param : D.transpose.mulVec (unitPolarOffset q)=
      (q 0*Real.cos (q 1)-1) • D 0+(q 0*Real.sin (q 1)) • D 1+q 2 • D 2 := by
    ext i; simp [transpose_apply,mulVec,dotProduct,Fin.sum_univ_three,unitPolarOffset,F3.source,cyl,basisVector]; ring
  have increment (b : V) : s.field (x+b)=u+s.rotation b := by simp [u,Generator.field];abel
  have f0 : s.rotation (D 0)=u := by
    change s.rotation ((-G⁻¹) • s.rotation u)=_
    rw [map_smul,square,smul_smul,neg_mul_neg,inv_mul_cancel₀ pG.ne',one_smul]
  have f1 : s.rotation (D 1)=ω⁻¹ • s.rotation u := by change s.rotation (ω⁻¹ • u)=_;rw [map_smul]
  have f2 : s.rotation (D 2)=0 := by change s.rotation (ω⁻¹ • s.spin)=_;rw [map_smul,spin,smul_zero]
  have vel : v=q 0 • (Real.cos (q 1) • u+(Real.sin (q 1)/ω) • s.rotation u) := by
    change s.field (rulerPoint x 1 D (unitPolarOffset q))=_
    rw [rulerPoint,one_smul,Cartesian.linear_apply,param,increment,map_add,map_add,map_smul,map_smul,map_smul,f0,f1,f2,smul_zero,add_zero]
    ext i;simp [div_eq_mul_inv];ring
  refine ⟨vel,?_⟩
  rw [vel,map_smul,map_add,map_smul,map_smul,square,←root]
  ext i;simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul];field_simp [nw];ring

/-- The unit-speed measurement selects the physical polar radius at
every displaced point: its squared angular speed is the original spin
square times the displaced radius squared. -/
theorem unit_spin_offset_speed (s : Generator 0) (x : V) (ns : s.spin≠0)
    (pure : dot s.spin s.translation=0) (unit : speedSq s x=dot s.spin s.spin) (q : V) :
    speedSq s (rulerPoint x 1 (screwBasis s (s.field x)) (unitPolarOffset q))=
      (q 0)^2*dot s.spin s.spin := by
  let u := s.field x
  let v := s.rotation u
  let G := dot s.spin s.spin
  let ω := Real.sqrt G
  have pG : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have root : ω^2=G := Real.sq_sqrt pG.le
  have nw : ω≠0 := (Real.sqrt_pos.mpr pG).ne'
  have orth : dotProduct s.spin u=0 := by
    simp [u,Generator.field,s.rotation_eq_cross,show dotProduct s.spin s.translation=0 from pure]
  have uu : dotProduct u u=G := unit
  have uv : dotProduct u v=0 := by simp [v,s.rotation_eq_cross]
  have vu : dotProduct v u=0 := (dotProduct_comm ..).trans uv
  have vv : dotProduct v v=G*G := by
    rw [show v=crossProduct s.spin u from s.rotation_eq_cross _,cross_dot_cross,orth,uu,zero_mul,sub_zero];rfl
  change dotProduct _ _=_
  rw [(unit_spin_offset_velocity s x ns pure q).1]
  change dotProduct (_ • (_ • u+(_/ω) • v)) (_ • (_ • u+(_/ω) • v))=(q 0)^2*G
  simp only [smul_dotProduct,dotProduct_smul,dotProduct_add,add_dotProduct,uu,uv,vu,vv,smul_eq_mul,
    mul_zero,zero_add,add_zero]
  rw [←root]
  field_simp;linear_combination (q 0)^2*ω^4*(Real.sin_sq_add_cos_sq (q 1))

/-- Relative to the fixed unit-radius physical ruler, the moving polar
ruler at the displaced point is rotated by exactly its longitude.
The third axis stays oriented by the original source spin. -/
theorem unit_spin_offset_basis (s : Generator 0) (x : V) (ns : s.spin≠0)
    (pure : dot s.spin s.translation=0) (q : V) (pr : 0<q 0) :
    let D := screwBasis s (s.field x)
    screwBasis s (screwTangentialVelocity s (rulerPoint x 1 D (unitPolarOffset q)) (q 0))=
      (F3.rotation (q 1)).transpose*D := by
  intro D
  let G := dot s.spin s.spin
  let ω := Real.sqrt G
  have pG : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have root : ω^2=G := Real.sq_sqrt pG.le
  have nw : ω≠0 := (Real.sqrt_pos.mpr pG).ne'
  obtain ⟨vel,rot⟩ := unit_spin_offset_velocity s x ns pure q
  let y := rulerPoint x 1 D (unitPolarOffset q)
  change s.field y=_ at vel
  change s.rotation (s.field y)=_ at rot
  have drift : screwAxialDrift s=0 := by simp [screwAxialDrift,pure]
  change screwBasis s (screwTangentialVelocity s y (q 0))=_
  rw [screwTangentialVelocity,drift,sub_zero]
  ext i j
  fin_cases i
  · change (-G⁻¹) * ((s.rotation ((q 0)⁻¹ • s.field y)) j)=_
    rw [map_smul,rot]
    change (-G⁻¹)*((q 0)⁻¹*((q 0)*(Real.cos (q 1)*(s.rotation (s.field x) j)-
      (Real.sin (q 1)*ω)*s.field x j)))=_
    simp [mul_apply,Fin.sum_univ_three,F3.rotation,D,screwBasis]
    change _ = -(Real.cos (q 1)*(G⁻¹*(s.rotation (s.field x) j)))+Real.sin (q 1)*(ω⁻¹*s.field x j)
    rw [←root];field_simp [nw,pr.ne'];ring
  · change ω⁻¹*((q 0)⁻¹*s.field y j)=_
    rw [vel]
    simp [mul_apply,Fin.sum_univ_three,F3.rotation,D,screwBasis]
    change ω⁻¹*((q 0)⁻¹*((q 0)*(Real.cos (q 1)*s.field x j+
      (Real.sin (q 1)/ω)*(s.rotation (s.field x) j))))=
      Real.sin (q 1)*(G⁻¹*(s.rotation (s.field x) j))+Real.cos (q 1)*(ω⁻¹*s.field x j)
    rw [←root];field_simp [nw,pr.ne'];ring
  · simp [mul_apply,Fin.sum_univ_three,F3.rotation,D,screwBasis]

end
end Ericksen.Plane.CylinderModes
