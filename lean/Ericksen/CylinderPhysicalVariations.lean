import Ericksen.CylinderTangentWeights

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local

/-- The transverse characteristic polynomial in the axial spectral gap. -/
def transversePencil (α β p t : ℝ) := (α+β*p^2-t)*(β-t)-(β*p)^2

/-- The determinant at every spectral parameter factors at the mixed cylinder. -/
theorem cylinder_pencil (a c b p t : ℝ) :
    let M := block a c b 1 0 p 1 0 0 1
    (M.transpose*M-t • (1:Mat)).det=(b^2-t)*transversePencil (a^2) (c^2) p t := by
  intro M
  simp [M,block,transversePencil,det_fin_three,mul_apply,Fin.sum_univ_three,Matrix.one_apply]; ring

/-- A simple characteristic polynomial makes the axial gap nonzero. The axial
stretch need not have a preassigned spectral index. -/
theorem simple_spectrum_gap (α β d p : ℝ) (v : Fin 3 → ℝ) (simple : Function.Injective v)
    (spectrum : ∀ t, (d-t)*transversePencil α β p t=(v 0-t)*(v 1-t)*(v 2-t)) :
    axialGap α β d p≠0 := by
  intro zero
  have root := spectrum d
  simp only [sub_self,zero_mul] at root
  have gap : transversePencil α β p d=0 := by
    unfold transversePencil; unfold axialGap at zero; linear_combination zero
  have neg (q : ℝ) := (hasDerivAt_id' d).const_sub q
  have pen := (((neg (α+β*p^2)).mul (neg β)).sub_const ((β*p)^2))
  have left := (neg d).mul pen
  have right := ((neg (v 0)).mul (neg (v 1))).mul (neg (v 2))
  have eq : (fun t => (d-t)*transversePencil α β p t) = fun t => (v 0-t)*(v 1-t)*(v 2-t) := funext spectrum
  have dh := congrArg (fun f : ℝ → ℝ => deriv f d) eq
  change deriv (fun t => (d-t)*transversePencil α β p t) d = _ at dh
  dsimp only [transversePencil] at dh
  rw [left.deriv,right.deriv] at dh
  change (-1)*transversePencil α β p d+(d-d)*_ = _ at dh
  rw [gap] at dh
  have i01 := simple.ne (show (0:Fin 3)≠1 by decide)
  have i02 := simple.ne (show (0:Fin 3)≠2 by decide)
  have i12 := simple.ne (show (1:Fin 3)≠2 by decide)
  rcases mul_eq_zero.mp root.symm with pair|last
  · rcases mul_eq_zero.mp pair with first|second
    · rw [←sub_eq_zero.mp first] at dh
      apply mul_ne_zero (sub_ne_zero.mpr i01.symm) (sub_ne_zero.mpr i02.symm)
      linear_combination dh
    · rw [←sub_eq_zero.mp second] at dh
      apply mul_ne_zero (sub_ne_zero.mpr i01) (sub_ne_zero.mpr i12.symm)
      linear_combination dh
  · rw [←sub_eq_zero.mp last] at dh
    apply mul_ne_zero (sub_ne_zero.mpr i02) (sub_ne_zero.mpr i12)
    linear_combination dh

/-- The 2×2 physical meridian metric in row scales α and d. -/
def quotientMetric (α d x u k l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α*x^2+d*k^2, α*x*u+d*k*l; α*x*u+d*k*l,α*u^2+d*l^2]

/-- Physical meridian area controls the metric determinant without phase terms. -/
theorem quotient_determinant (α d x u k l : ℝ) :
    (quotientMetric α d x u k l).det=α*d*(x*l-u*k)^2 := by
  simp [quotientMetric,det_fin_two]; ring

/-- Radial and axial inverse phase currents are components of the inverse physical
metric applied to the phase covector. Component factors α and d are explicit. -/
theorem inverse_covector (α d x u k l P Q : ℝ) (na : α≠0) (nd : d≠0) (area : x*l-u*k≠0) :
    let N := quotientMetric α d x u k l
    α*(N⁻¹.mulVec ![P,Q]) 0 = ((l^2+α/d*u^2)*P-(k*l+α/d*x*u)*Q)/(x*l-u*k)^2 ∧
    d*(N⁻¹.mulVec ![P,Q]) 1 = ((x^2+d/α*k^2)*Q-(x*u+d/α*k*l)*P)/(x*l-u*k)^2 := by
  intro N
  rw [Matrix.inv_def,show N.det=α*d*(x*l-u*k)^2 from quotient_determinant ..]
  simp [N,Ring.inverse_eq_inv,quotientMetric,adjugate_fin_two,mulVec,dotProduct,Fin.sum_univ_two]
  constructor <;> field_simp [na,nd,area] <;> ring

variable {p A F J U Q V D : ℝ} {x u y h v k l : ℝ → ℝ}

/-- The fixed forward slope differentiates h² times the phase covector. -/
theorem forward_current_jet {P : ℝ → ℝ} {b₀ b₁ : ℝ} (radius : Entry h 1 F) (phase : Entry P b₀ b₁) :
    HasDerivAt (fun t => (h t)^2*P t) (b₁+2*F*b₀) 0 := by
  convert (radius.jet.pow 2).mul phase.jet using 1
  simp [radius.at_zero,phase.at_zero]; ring

/-- First variations of both physical inverse-covector components at the
cylinder, with radial phase b₀ and zero base axial phase. -/
theorem inverse_current_jets (j : BlockJet p A F J U Q V D x u y h v k l)
    (α d : ℝ) {P H : ℝ → ℝ} {b₀ b₁ b₂ : ℝ} (rad : Entry P b₀ b₁) (ax : Entry H 0 b₂) :
    HasDerivAt (fun t => (((l t)^2+α/d*(u t)^2)*P t-(k t*l t+α/d*x t*u t)*H t)/
      (x t*l t-u t*k t)^2) (b₁-2*A*b₀) 0 ∧
    HasDerivAt (fun t => (((x t)^2+d/α*(k t)^2)*H t-(x t*u t+d/α*k t*l t)*P t)/
      (x t*l t-u t*k t)^2) (b₂-(U+d/α*V)*b₀) 0 := by
  have den := (((j.xx.jet.mul j.ll.jet).sub (j.xu.jet.mul j.kk.jet)).pow 2)
  have nz : (x 0*l 0-u 0*k 0)^2≠0 := by simp [j.xx.at_zero,j.ll.at_zero,j.xu.at_zero,j.kk.at_zero]
  have rr := ((j.ll.jet.pow 2).add ((j.xu.jet.pow 2).const_mul (α/d))).mul rad.jet
  have rz := ((j.kk.jet.mul j.ll.jet).add ((j.xx.jet.const_mul (α/d)).mul j.xu.jet)).mul ax.jet
  have zz := ((j.xx.jet.pow 2).add ((j.kk.jet.pow 2).const_mul (d/α))).mul ax.jet
  have zr := ((j.xx.jet.mul j.xu.jet).add ((j.kk.jet.const_mul (d/α)).mul j.ll.jet)).mul rad.jet
  constructor
  · convert (rr.sub rz).div den nz using 1
    simp [j.xx.at_zero,j.ll.at_zero,j.xu.at_zero,j.kk.at_zero,rad.at_zero,ax.at_zero]; ring
  · convert (zz.sub zr).div den nz using 1
    simp [j.xx.at_zero,j.ll.at_zero,j.xu.at_zero,j.kk.at_zero,rad.at_zero,ax.at_zero]

/-- All four transverse first variations are differentiated from the seven Jacobian
entries. The two off-diagonal displacement derivatives occur together in rz. -/
theorem transverse_entry_jets (j : BlockJet p A F J U Q V D x u y h v k l) (α β d : ℝ) :
    HasDerivAt (fun t => α*(x t)^2+β*(y t)^2+d*(k t)^2) (2*(α*A+β*(p^2*F+p*J))) 0 ∧
    HasDerivAt (fun t => β*(h t)^2) (2*β*F) 0 ∧
    HasDerivAt (fun t => α*(u t)^2+β*(v t)^2+d*(l t)^2) (2*d*D) 0 ∧
    HasDerivAt (fun t => α*x t*u t+β*y t*v t+d*k t*l t) (α*U+β*p*Q+d*V) 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · convert (((j.xx.jet.pow 2).const_mul α).add ((j.yy.jet.pow 2).const_mul β)).add
      ((j.kk.jet.pow 2).const_mul d) using 1
    simp [j.xx.at_zero,j.yy.at_zero,j.kk.at_zero]; ring
  · convert (j.hh.jet.pow 2).const_mul β using 1
    simp [j.hh.at_zero]; ring
  · convert (((j.xu.jet.pow 2).const_mul α).add ((j.vv.jet.pow 2).const_mul β)).add
      ((j.ll.jet.pow 2).const_mul d) using 1
    simp [j.xu.at_zero,j.vv.at_zero,j.ll.at_zero]; ring
  · convert (((j.xx.jet.const_mul α).mul j.xu.jet).add ((j.yy.jet.const_mul β).mul j.vv.jet)).add
      ((j.kk.jet.const_mul d).mul j.ll.jet) using 1
    simp [j.xx.at_zero,j.xu.at_zero,j.yy.at_zero,j.vv.at_zero,j.kk.at_zero,j.ll.at_zero]

end
end Ericksen.Plane.CylinderModes
