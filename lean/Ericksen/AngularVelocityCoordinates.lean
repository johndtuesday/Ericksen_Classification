import Ericksen.LocalChartIndexReduction

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility
local notation "E" => Complex.equivRealProdCLM
local notation "C" => ContinuousLinearEquiv.finTwoArrow ℝ ℝ

/-- Complex displacement from the paper's marked equatorial angular label. -/
def angularLabel (z : ℂ) : ℝ×ℝ := E z+(Real.pi/2,0)

/-- Physical point of the angular chart centered on the chosen equatorial mark. -/
def angularMark (Q : Mat) (z : ℂ) := regularShellMark 0 Q (angularLabel z)

/-- Actual colatitude and longitude velocities in the complex displacement chart. -/
def angularVelocity (Q : Mat) (A : V → V) (z : ℂ) : ℂ :=
  (E).symm ((Real.sin (angularLabel z).1)⁻¹ • angularQuotientFlux A 0 Q 0 (angularLabel z))

/-- The archived angular index is a local winding of these same coordinate velocities. -/
theorem angular_velocity_local_index {Q : Mat} {A : V → V} {k : ℤ}
    (h : sphereVelocityIndex A Q (Real.pi/2,0) k) : planarLocalIndex (angularVelocity Q A) 0 k := by
  obtain ⟨R,pos,_,wind⟩:=h
  refine ⟨R,pos,fun r hr tiny=>?_⟩
  have label (v : ℂ) : (C) (planarComplexCoord.symm v+(C).symm (Real.pi/2,0))=angularLabel v:=by
    simp [planarComplexCoord,angularLabel]
  have output (w : ℝ×ℝ) : planarComplexCoord ((C).symm w)=(E).symm w:=by simp [planarComplexCoord]
  simpa only [planarComplexField,chartFluxField,label,output,angularVelocity] using wind r hr tiny

/-- The two angular derivative columns are the meridional unit tangent and
the longitudinal unit tangent multiplied by the sine of colatitude. -/
theorem shell_differential_rows (Q : Mat) (w h : ℝ×ℝ) :
    let B : Mat:=fun i=>shellUnitRow Q i w
    fderiv ℝ (regularShellMark 0 Q) w h=B.transpose.mulVec ![0,h.1,h.2*Real.sin w.1] := by
  intro B
  let S:=regularShellMark 0 Q
  let D:=fderiv ℝ S w
  have jet:=((regular_shell_mark_smooth 0 Q).differentiable (by decide) w).hasFDerivAt
  obtain ⟨vm,va,_⟩:=shell_flux_coordinate_jets 0 Q w.1 w.2
  have m : D (1,0)=B 1:=(jet.comp_hasDerivAt_of_eq w.1 ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)) rfl).unique vm
  have a : D (0,1)=Real.sin w.1 • B 2:=(jet.comp_hasDerivAt_of_eq w.2 ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)) rfl).unique va
  change D h=_
  rw [show h=h.1 • ((1,0):ℝ×ℝ)+h.2 • (0,1) by ext <;> simp,map_add,map_smul,map_smul,m,a]
  ext i;simp [mulVec,dotProduct,Fin.sum_univ_three];ring

/-- The angular parametrization is immersive at every nonpolar label in
an orthogonal ruler. -/
theorem shell_differential_injective (Q : Mat) (o : Q.transpose*Q=1) (w : ℝ×ℝ) (np : Real.sin w.1≠0) :
    Function.Injective (fderiv ℝ (regularShellMark 0 Q) w) := by
  let B : Mat:=fun i=>shellUnitRow Q i w
  have ort : B*B.transpose=1:=mul_eq_one_comm.mp (polar_directions_orthogonal Q o w.1 w.2)
  intro a b eq
  rw [shell_differential_rows,shell_differential_rows] at eq
  have h:=congrArg B.mulVec eq
  change B.mulVec (B.transpose.mulVec _) = B.mulVec (B.transpose.mulVec _) at h
  simp only [mulVec_mulVec,ort,one_mulVec] at h
  exact Prod.ext (congrFun h 1) (mul_right_cancel₀ np (congrFun h 2))

/-- The angular chart pushes its own coordinate velocity to the original
Cartesian field at a tangent mark with nonzero sine. -/
theorem angular_velocity_push_at (Q : Mat) (o : Q.transpose*Q=1) (A : V → V) (z : ℂ)
    (np : Real.sin (angularLabel z).1≠0)
    (tan : dot (angularMark Q z) (A (angularMark Q z))=0) :
    fderiv ℝ (angularMark Q) z (angularVelocity Q A z)=A (angularMark Q z) := by
  let w:=angularLabel z
  let B : Mat:=fun i=>shellUnitRow Q i w
  let v:=A (angularMark Q z)
  have ort : B.transpose*B=1:=polar_directions_orthogonal Q o w.1 w.2
  have rad : dot (B 0) v=0:=by simpa [angularMark,regularShellMark,shellPoint,B,shellUnitRow,w,v] using tan
  have label : HasFDerivAt angularLabel (E).toContinuousLinearMap z:=(E).hasFDerivAt.add_const _
  have chain:=(((regular_shell_mark_smooth 0 Q).differentiable (by decide) w).hasFDerivAt.comp z label).fderiv
  change fderiv ℝ (regularShellMark 0 Q ∘ angularLabel) z _=v
  rw [chain,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (regularShellMark 0 Q) w (E ((E).symm _))=v
  rw [(E).apply_symm_apply,shell_differential_rows]
  change B.transpose.mulVec _=v
  apply Eq.trans _ (show B.transpose.mulVec (B.mulVec v)=v by rw [mulVec_mulVec,ort,one_mulVec])
  apply congrArg B.transpose.mulVec
  ext i;fin_cases i
  · exact rad.symm
  · change (Real.sin w.1)⁻¹*(Real.sin w.1*dot (B 1) v)=dot (B 1) v
    rw [←mul_assoc,inv_mul_cancel₀ np,one_mul]
  · change ((Real.sin w.1)⁻¹*(dot (B 2) v-0*Real.sin w.1*dot (B 0) v))*Real.sin w.1=dot (B 2) v
    simp only [zero_mul,sub_zero];field_simp [show Real.sin w.1≠0 from np]

end
end Ericksen.Plane.Dilation
