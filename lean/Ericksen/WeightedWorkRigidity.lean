import Ericksen.CorrectedSphereWork

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- A continuous angular field with nonpositive exponentially weighted square integral
vanishes at every closed-rectangle label, including poles and seams. -/
theorem weighted_sphere_square_rigidity (Z : ℝ×ℝ→V) (h : ℝ×ℝ→ℝ) (cz : Continuous Z) (ch : Continuous h)
    (sign : roundAreaIntegral (fun b=>Real.exp (h b)*dot (Z b) (Z b))≤0) :
    ∀ b∈sphereWorkDomain,Z b=0 := by
  let a:=fun b=>Real.exp (h b/2)
  have ca : Continuous a:=Real.continuous_exp.comp (ch.div_const 2)
  have eq (b) : dot (a b • Z b) (a b • Z b)=Real.exp (h b)*dot (Z b) (Z b):=by
    change dotProduct (_ • _) (_ • _)=_
    rw [smul_dotProduct,dotProduct_smul]
    change a b*(a b*dot _ _)=_
    rw [←mul_assoc,show a b*a b=Real.exp (h b) by rw [←Real.exp_add];congr 1;ring]
  have zero:=sphere_square_rigidity (fun b=>a b • Z b) (ca.smul cz) (by
    change roundAreaIntegral (fun b=>dot (a b • Z b) (a b • Z b))≤0
    simpa only [eq] using sign)
  intro b hb;exact (smul_eq_zero.mp (zero b hb)).resolve_left (Real.exp_ne_zero _)

/-- Nonnegative corrected inverse work forces pure-dilation matching throughout
the punctured source. No pressure is required beyond the inverse Gram hypothesis. -/
theorem inverse_work_radial_rigidity (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) :
    let G:=puncturedPlacementInverse F q
    (∀ b∈sphereWorkDomain,∃ K,gramEnergy G =ᶠ[𝓝 (regularShellMark p T b)] fun _=>K) →
    let X:=regularShellMark q U;let Z:=eulerMismatchField F q p;let ell:=inverseRadiusProfile F p q U
    0≤roundAreaIntegral (fun b=>let x:=X b
      Real.exp (-3*ell b)*dot (divergence (pullMetric G) (F x)) (fderiv ℝ F x (Z x))) →
    ∀ x,x≠q → fderiv ℝ F x (x-q)=F x-p := by
  intro G gram X Z ell sign
  have work:=corrected_inverse_sphere_work F Y D q p U T g c cy cd ou du ot dt sg sc data gram
  change _= -3*roundAreaIntegral (fun b=>Real.exp (-5*ell b)*dot (Z (X b)) (Z (X b))) at work
  rw [work] at sign
  have pl:=single_sheet_punctured_placement F Y D q p U T g c cy cd ou du ot dt sg sc data
  have rf:=(punctured_inverse_calculus F Y D q p pl).1
  have ce : Continuous ell:=((punctured_inverse_profiles F (fun _=>0) p q U ou
    (fun y ny=>⟨(rf y ny).1,(rf y ny).2.1⟩) (fun _ _=>contDiffAt_const)).1).continuous
  have cz : Continuous (fun b=>Z (X b)):=continuous_iff_continuousAt.mpr fun b=>
    ((euler_mismatch_regular F q p _ (data _ (unit_mark_noncentral q U ou b)).1).continuousAt).comp
      (regular_shell_mark_smooth q U).continuous.continuousAt
  have zero:=weighted_sphere_square_rigidity _ (fun b=> -5*ell b) cz (continuous_const.mul ce) (by linarith only [sign])
  apply punctured_radial_match F Y D q p U g cy cd ou du sg data
  intro b hb;have pt:=data _ (unit_mark_noncentral q U ou b)
  exact (mismatch_zero_iff_radial_match F q p _ (pt.1.differentiableAt (by decide)) pt.2.1).1 (zero b hb)

end
end Ericksen.Plane.Dilation
