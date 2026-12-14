import Ericksen.FixedAxisTraceSplit
import Ericksen.PrincipalParameters
import Ericksen.NetAffineAlternative
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.OrbitPair
open scoped ContDiff
noncomputable section

/-- The trace and determinant of a measured double spectrum. No
regularity of the pointwise diagonalizer is needed. -/
theorem double_strain_invariants {G U : Mat} {m s : ℝ} (u : U.transpose*U=1)
    (g : G=BlockStress.conjugate U (diagonal ![m,m,s])) : tr G=2*m+s ∧ G.det=m^2*s := by
  subst G
  have trEq:=congrFun (BlockStress.pair_conj U (diagonal ![m,m,s]) u) 0
  change tr _=tr (diagonal ![m,m,s]) at trEq
  constructor
  · rw [trEq];simp [tr,Fin.sum_univ_three];ring
  · simp only [BlockStress.conjugate,det_mul,det_transpose,det_diagonal,Fin.prod_univ_three]
    change U.det * (m * m * s) * U.det = m ^ 2 * s
    linear_combination m^2*s*(BlockStress.det_square U u)

/-- Aligning a fixed material repeated eigenvector preserves the two
transverse eigenvalues and gives a measured Gram matrix with zero axial
cross terms. -/
theorem double_axis_posed_data {c : Chart} {m s : ℝ} {d : V} (unit : dot d d=1)
    (axis : ∀ᶠ y in 𝓝 c.base.coords,(pullMetric (placed c) y).mulVec d=m • d)
    (spec : ∀ᶠ y in 𝓝 c.base.coords,∃ U : Mat,U.transpose*U=1 ∧ pullMetric (placed c) y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    ∃ (p : SourcePose) (o : V) (mark : p.act o=c.base.coords),
      let C:=p.chart c o mark;let G:=pullMetric (placed C)
      ∀ᶠ z in 𝓝 o,G z=blockMatrix (G z 0 0) (G z 0 1) (G z 1 1) m ∧
        (G z).mulVec (basisVector 2)=m • basisVector 2 ∧ tr (G z)=2*m+s ∧ (G z).det=m^2*s := by
  have nz : d≠0:=by intro z;simp [z,dot] at unit
  obtain ⟨p,h,ph,scaled⟩:=align_source_axis d nz
  let o:=p.back c.base.coords
  have mark : p.act o=c.base.coords:=p.act_back _
  let C:=p.chart c o mark
  let G:=pullMetric (placed C)
  have lim : Tendsto p.act (𝓝 o) (𝓝 c.base.coords):=mark ▸ ((SourcePose.linear p.Q).hasFDerivAt.add_const p.shift : HasFDerivAt p.act _ o).continuousAt.tendsto
  refine ⟨p,o,mark,?_⟩
  filter_upwards [lim.eventually axis,lim.eventually spec,lim.eventually (c.openSource.mem_nhds c.hasBase)] with z ax ⟨U,u,g⟩ mem
  have eq : G z=p.Q.transpose*pullMetric (placed c) (p.act z)*p.Q:=SourcePose.chart_metric (mark:=mark) mem
  let E:=basisVector (n:=3) 2
  have dQ : p.Q.mulVec E=h⁻¹ • d:=by rw [←scaled,smul_smul,inv_mul_cancel₀ ph.ne',one_smul]
  have ax' : (G z).mulVec E=m • E:=by
    rw [eq,←mulVec_mulVec,←mulVec_mulVec,dQ,mulVec_smul,ax,smul_comm h⁻¹ m,←dQ,mulVec_smul,mulVec_mulVec,p.unit,one_mulVec]
  have col (i : Fin 3) : G z i 2=if i=2 then m else 0:=by
    have h:=congrFun ax' i
    simpa [E,basisVector,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using h
  have sym (i j : Fin 3) :=pullMetric_symmetric (placed C) z i j
  have block : G z=blockMatrix (G z 0 0) (G z 0 1) (G z 1 1) m:=by
    have swap (i j : Fin 3) : G z i j=G z j i:=sym i j
    ext i j;fin_cases i <;> fin_cases j <;> simp [blockMatrix,col,swap 2 0,swap 2 1,swap 1 0]
  have ut : (p.Q.transpose*U).transpose*(p.Q.transpose*U)=1:=by
    rw [transpose_mul,transpose_transpose];simp only [←Matrix.mul_assoc];rw [Matrix.mul_assoc U.transpose,mul_eq_one_comm.mp p.unit,mul_one,u]
  have rep : G z=BlockStress.conjugate (p.Q.transpose*U) (diagonal ![m,m,s]):=by
    rw [eq,g];simp [BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]
  exact ⟨block,ax',double_strain_invariants ut rep⟩

/-- The aligned Gram block is a transverse principal-coordinate input
with a pressure from the original physical equilibrium, positive gap,
and all three axial derivatives zero. -/
theorem repeated_transverse_block {c : Chart} (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ds : m≠s)
    {d : V} (unit : dot d d=1) (axis : ∀ᶠ y in 𝓝 c.base.coords,(pullMetric (placed c) y).mulVec d=m • d)
    (spec : ∀ᶠ y in 𝓝 c.base.coords,∃ U : Mat,U.transpose*U=1 ∧ pullMetric (placed c) y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    Nonempty (TransverseBlock c) := by
  obtain ⟨p,o,mark,data⟩:=double_axis_posed_data unit axis spec
  let C:=p.chart c o mark;let F:=placed C;let G:=pullMetric F
  have incC : incompressible C:=SourcePose.chart_incompressible inc
  obtain ⟨P,_,bal,_⟩:=metric_pressures_of_incompressible C incC
  have src : C.source∈𝓝 o:=C.openSource.mem_nhds C.hasBase
  have sur : ∀ᶠ y in 𝓝 o,Function.Surjective (fderiv ℝ F y):=by
    filter_upwards [src] with y mem
    exact LinearMap.surjective_of_injective (f:=(fderiv ℝ F y).toLinearMap) (placed_derivative_injective C mem)
  have sf : ContDiffAt ℝ 3 F o:=(C.smooth.contDiffAt src).of_le (by decide)
  have mixed:=fixed_axis_translation sf sur (data.mono fun _ h=>h.2.1) (data.mono fun _ h=>h.2.2.1)
  have gp : 0<(m-s)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr ds)
  have eq : (fun z=>blockMatrix (G z 0 0) (G z 0 1) (G z 1 1) m) =ᶠ[𝓝 o] G:=data.mono fun _ h=>h.1.symm
  refine ⟨⟨p,o,mark,_,_,_,m,m+s,(m-s)^2,pm,gp,P,pressure_of_stress_germ eq bal,?_⟩⟩
  obtain ⟨U,op,base,_,vol⟩:=incC.1
  filter_upwards [src,data,mixed,op.mem_nhds base] with y hy z h inU
  have smooth : ContDiffAt ℝ ∞ F y:=C.smooth.contDiffAt (C.openSource.mem_nhds hy)
  have df:=smooth.differentiableAt (by simp)
  have r:=z.1
  change G y=blockMatrix (G y 0 0) (G y 0 1) (G y 1 1) m at r
  have ts:=z.2.2.1;change tr (G y)=_ at ts;rw [r] at ts;simp [tr,blockMatrix,Fin.sum_univ_three] at ts
  have det : (G y).det=1:=by
    change (pullMetric F y).det=1
    rw [pullMetric,chartJac_eq df,det_mul,det_transpose];change jacobian C ⟨y⟩*jacobian C ⟨y⟩=1;rw [vol y inU,one_mul]
  have dm : (G y 0 0*G y 1 1-(G y 0 1)^2)*m=(G y).det:=by
    conv_rhs=>rw [r]
    simp [blockMatrix,det_fin_three];ring
  have gap : (G y 0 0-G y 1 1)^2+4*(G y 0 1)^2=(m-s)^2:=by
    have prod : G y 0 0*G y 1 1-(G y 0 1)^2=m*s:=by apply mul_right_cancel₀ pm.ne';rw [dm,z.2.2.2];ring
    have sum : G y 0 0+G y 1 1=m+s:=by linarith
    calc _=(G y 0 0+G y 1 1)^2-4*(G y 0 0*G y 1 1-(G y 0 1)^2) := by ring
         _=_ := by rw [sum,prod];ring
  have pos (i : Fin 3) : 0<G y i i:=by
    rw [show G y i i=_ from (metric_entry_eq df i i).symm]
    change 0 < dot (fderiv ℝ F y (basisVector i)) (fderiv ℝ F y (basisVector i))
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun a _=>mul_self_nonneg _))
    intro zero
    have bad:=placed_derivative_injective C hy ((dotProduct_self_eq_zero.mp zero.symm).trans (map_zero _).symm)
    have hi:=congrFun bad i;simp [basisVector] at hi
  have vertical (i j : Fin 3) : partialD 2 (fun z=>G z i j) y=0:=by
    have eg : (fun z=>G z i j) =ᶠ[𝓝 y] (fun z=>dot (pd i F z) (pd j F z)):=by
      filter_upwards [(C.openSource.mem_nhds hy)] with w mem
      exact (metric_entry_eq ((C.smooth.contDiffAt (C.openSource.mem_nhds mem)).differentiableAt (by simp)) i j).symm
    change pd 2 (fun z=>G z i j) y=_
    rw [pd_congr eg,normal_pd_dot ((pd_smooth smooth i).differentiableAt (by simp)) ((pd_smooth smooth j).differentiableAt (by simp)),show pd 2 (pd i F) y=0 from h.2 _,show pd 2 (pd j F) y=0 from h.2 _]
    simp [dot]
  exact ⟨r,by linarith,dm.trans det,gap,pos 0,pos 1,material_gram_smooth C hy 0 0,material_gram_smooth C hy 0 1,material_gram_smooth C hy 1 1,vertical 0 0,vertical 0 1,vertical 1 1⟩

end
end Ericksen.Repeated
