import Ericksen.LogShearChart

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
noncomputable section

/-- For two prescribed positive planar stretches p<t, choose a²=pt
and aσ=t−p. The left Gram block then has the prescribed squared
stretches and the axial eigenvalue b². -/
theorem log_shear_planar_spectrum {p t a : ℝ} (b : ℝ) 
    (ha : 0<a) (scale : a^2=p*t) :
    ∃ W : Mat,W.transpose*W=1 ∧
      let L:=logShearBlock a 1 ((t-p)/a) b
      L*L.transpose=BlockStress.conjugate W (diagonal ![p^2,t^2,b^2]) := by
  let n := Real.sqrt (a^2+p^2)
  have hn : 0<n := Real.sqrt_pos.mpr (by positivity)
  have nn : n^2=a^2+p^2 := Real.sq_sqrt (by positivity)
  let V₀ : Mat := !![a,p,0;-p,a,0;0,0,n]
  let W : Mat := n⁻¹ • V₀
  have orth : W.transpose*W=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W,V₀,transpose_apply,mul_apply,Fin.sum_univ_three,one_apply,hn.ne',smul_eq_mul] <;>
      field_simp [hn.ne'] <;> nlinarith only [nn]
  refine ⟨W,orth,?_⟩
  let L := logShearBlock a 1 ((t-p)/a) b
  have form : L=!![a,0,0;t-p,a,0;0,0,b] := by
    simp [L,logShearBlock,show a*((t-p)/a)=t-p by field_simp]
  have e : L*L.transpose*V₀=V₀*diagonal ![p^2,t^2,b^2] := by
    rw [form]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V₀,mul_apply,Matrix.vecMul,dotProduct,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,transpose_apply,Fin.sum_univ_three,diagonal_apply] <;>
      (ring_nf; try simp [show a^3=p*t*a by rw [pow_succ,scale],scale]; ring)
  change L*L.transpose=_
  have ew : L*L.transpose*W=W*diagonal ![p^2,t^2,b^2] := by
    simp only [W,Matrix.mul_smul,Matrix.smul_mul,e]
  calc
    _=L*L.transpose*(W*W.transpose) := by rw [mul_eq_one_comm.mp orth,mul_one]
    _=BlockStress.conjugate W (diagonal ![p^2,t^2,b^2]) := by rw [←Matrix.mul_assoc,ew]; rfl

/-- A cyclic relabeling puts the axial eigenvalue first in an ordered
spectrum without changing the physical shear block. -/
theorem log_shear_cycle_frame {S W : Mat} {u v b : ℝ} (orth : W.transpose*W=1)
    (h : S=BlockStress.conjugate W (diagonal ![u,v,b])) :
    ∃ U : Mat,U.transpose*U=1 ∧ S=BlockStress.conjugate U (diagonal ![b,u,v]) := by
  let P := F5.perm
  have po : P.transpose*P=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P,F5.perm,mul_apply,transpose_apply,Fin.sum_univ_three,one_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have cyc : P*diagonal ![b,u,v]*P.transpose=diagonal ![u,v,b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P,F5.perm,mul_apply,transpose_apply,Fin.sum_univ_three,diagonal_apply,Matrix.vecMul,dotProduct,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  refine ⟨W*P,?_ ,?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc W.transpose,orth,one_mul,po]
  · rw [h,←cyc]; simp only [BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]

end
end Ericksen.Plane.Meridian
