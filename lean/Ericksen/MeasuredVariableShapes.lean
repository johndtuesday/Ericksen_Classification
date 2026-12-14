import Ericksen.AdaptedLeafShape

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- Both symmetric second forms of B.10, with their individual tangent
lengths restored. These are contractions of second derivatives of two actual
Cartesian maps whose five Gram entries have the displayed adapted forms. -/
theorem both_measured_shapes {X Y : V→V} {G A D : V→ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (sy : ContDiffAt ℝ 2 Y z) (sg : DifferentiableAt ℝ G z)
    (sa : DifferentiableAt ℝ A z) (sd : DifferentiableAt ℝ D z) (pg : 0<G z) (pu : 0<z 2)
    (cx : adaptedLeafGram X G A D (fun _=>1) (fun _=>1) z)
    (cy : adaptedLeafGram Y G A D (fun u=>u^2) (fun u=>u⁻¹) z) :
    let u:=z 2;let g:=G z;let q:=pd 0 A z;let α:=pd 1 A z
    let τ:=(α+pd 0 D z-2*D z*pd 0 G z/g)/2
    let ℓ:=pd 1 D z/g-pd 2 G z+A z*pd 0 G z-D z*pd 1 G z/g^2
    let B:=adaptedBending X z g (A z) (D z) g
    let H:=adaptedBending Y z g (A z) (D z) (Real.sqrt u*g)
    B 0 0=q*g ∧ B 0 1=g*τ ∧ B 1 1=g^2*ℓ ∧
    H 0 0=u^2*(Real.sqrt u*g*(q-u⁻¹)) ∧
    H 0 1=u*(g/Real.sqrt u)*(τ/u+(u^3-1)/(2*u)*α) ∧
    H 1 1=(g/Real.sqrt u)^2*(Real.sqrt u*(ℓ+g/(2*u))) := by
  obtain ⟨xx,xy,yy⟩:=adapted_bending_from_gram sx sg sa sd (differentiableAt_const 1) (differentiableAt_const 1) pg cx (G z)
  obtain ⟨XX,XY,YY⟩:=adapted_bending_from_gram sy sg sa sd (differentiableAt_id.pow 2)
    (differentiableAt_id.inv pu.ne') pg cy (Real.sqrt (z 2)*G z)
  dsimp only at *
  simp only [deriv_const,deriv_pow,deriv_inv',id_eq,pow_one] at xx xy yy XX XY YY
  have sq:=Real.sq_sqrt pu.le
  have nz:=(Real.sqrt_pos.mpr pu).ne'
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination xx/2
  · linear_combination xy/2
  · linear_combination (norm := field_simp [pg.ne'] <;> ring) yy/2
  · linear_combination (norm := field_simp [pu.ne'] <;> ring) XX/2
  · linear_combination (norm := field_simp [pg.ne',pu.ne',nz] <;> ring_nf <;> simp only [sq] <;> ring) XY/2
  · linear_combination (norm := field_simp [pg.ne',pu.ne',nz] <;> ring_nf <;> simp only [sq] <;> ring) YY/2

end
end Ericksen.Variable
