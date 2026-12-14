import Ericksen.ReciprocalSectionWork

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- On a complete unit section, locally constant Gram energy alone identifies physical force
work with three times the squared pushed mismatch. A pressure potential is unnecessary. -/
theorem regular_gram_force_work (F : V→V) (Y D : Generator 1) (q p : V) (U : Mat) (g : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2))
    (pl : puncturedLocalPlacement F Y D q)
    (gram : ∀ b∈sphereWorkDomain,∃ K,gramEnergy F =ᶠ[𝓝 (regularShellMark q U b)] fun _=>K) :
    let X:=regularShellMark q U;let Z:=eulerMismatchField F q p
    roundAreaIntegral (fun b=>dot (divergence (pullMetric F) (X b)) (Z (X b)))=
      3*roundAreaIntegral (fun b=>let v:=fderiv ℝ F (X b) (Z (X b));dot v v) := by
  intro X Z
  have nx (b) :=unit_mark_noncentral q U ou b
  have pt (b) :=pl _ (nx b)
  let m:=fun b : ℝ×ℝ=>angularMismatch D g (vectorShellProfile F q p U) b.1 b.2
  have push (b) : fderiv ℝ F (X b) (Z (X b))=m b:=
    (euler_mismatch_push F q p _ ((pt b).1.differentiableAt (by decide)) (pt b).2.1).trans
    (physical_euler_mismatch F Y D q p U g b.1 b.2 cy cd ou du sg ((pt b).1.differentiableAt (by decide)) (pt b).2.2)
  have work:=regular_sphere_vector_energy F Y D q p U g cy cd ou du sg (fun b=>(pt b).1)
    (fun b _=>(eventually_ne_nhds (nx b)).mono fun v nv=>(pl v nv).2.2)
  unfold roundAreaIntegral
  refine Eq.trans ?_ (work.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc;intro b hb
    obtain ⟨K,hK⟩:=gram b hb
    change Real.sin b.1*dot (divergence (pullMetric F) (X b)) (Z (X b))=Real.sin b.1*dot (placedLaplacian F (X b)) (m b)
    apply congrArg (Real.sin b.1 * ·)
    rw [fixed_gram_laplacian_force F _ (pt b).1 hK]
    change dotProduct ((chartJac F (X b)).transpose.mulVec _) (Z (X b))=dot _ (m b)
    rw [dotProduct_comm,dotProduct_mulVec,vecMul_transpose]
    change dotProduct ((chartJac F (X b)).mulVec (Z (X b))) _=_
    rw [chartJac_eq ((pt b).1.differentiableAt (by decide)),mat_action,push];exact dotProduct_comm ..
  · congr 1;apply setIntegral_congr_fun measurableSet_Icc;intro b _
    exact congrArg (fun v=>Real.sin b.1*dot v v) (push b).symm

/-- The inverse physical work pulled onto the source unit sphere has weight exp(-3ℓ)
on the force and exp(-5ℓ) on the energy. The inverse and both weights are derived
from the forward placement. Gram constancy is needed only at target unit marks. -/
theorem corrected_inverse_sphere_work (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) :
    let G:=puncturedPlacementInverse F q
    (∀ b∈sphereWorkDomain,∃ K,gramEnergy G =ᶠ[𝓝 (regularShellMark p T b)] fun _=>K) →
    let X:=regularShellMark q U;let Z:=eulerMismatchField F q p;let ell:=inverseRadiusProfile F p q U
    roundAreaIntegral (fun b=>let x:=X b
      Real.exp (-3*ell b)*dot (divergence (pullMetric G) (F x)) (fderiv ℝ F x (Z x)))=
      -3*roundAreaIntegral (fun b=>Real.exp (-5*ell b)*dot (Z (X b)) (Z (X b))) := by
  intro G gram X Z ell
  have pl:=single_sheet_punctured_placement F Y D q p U T g c cy cd ou du ot dt sg sc data
  obtain ⟨_,rg,vg⟩:=punctured_inverse_calculus F Y D q p pl
  have calcG : puncturedLocalPlacement G D Y p:=fun y ny=>⟨(rg _ ny).2.1,vg _ ny,(rg _ ny).2.2⟩
  let v:=regularShellMark p T;let Zi:=eulerMismatchField G p q;let m:=measuredOrbitMap F q p U T c
  let f:=divergence (pullMetric G)
  let h:=fun b=>dot (f (v b)) (Zi (v b))
  let e:=fun b=>let w:=fderiv ℝ G (v b) (Zi (v b));dot w w
  let j:=fun b=>dot (f (F (X b))) (fderiv ℝ F (X b) (Z (X b)))
  let a:=fun b=>dot (Z (X b)) (Z (X b))
  have work : roundAreaIntegral h=3*roundAreaIntegral e:=
    regular_gram_force_work G D Y p q T c cd cy ot dt sc calcG gram
  have sub:=forward_round_substitution F Y D q p U T g c cy cd ou du ot dt sg sc pl
  have read (b) : h (m b)= -j b ∧ e (m b)=Real.exp (-2*ell b)*a b:=
    reciprocal_work_readings F Y D q p U T c cy cd ou ot dt sc pl b
  have sh : roundAreaIntegral h= -roundAreaIntegral (fun b=>Real.exp (-3*ell b)*j b):=by
    rw [sub h];unfold roundAreaIntegral;rw [←integral_neg]
    apply setIntegral_congr_fun measurableSet_Icc;intro b _
    change Real.sin b.1*(h (m b)*_)=_
    rw [(read b).1];ring
  have se : roundAreaIntegral e=roundAreaIntegral (fun b=>Real.exp (-5*ell b)*a b):=by
    rw [sub e];apply setIntegral_congr_fun measurableSet_Icc;intro b _
    change Real.sin b.1*(e (m b)*_)=_
    rw [(read b).2]
    have w : Real.exp (-5*ell b)=Real.exp (-2*ell b)*Real.exp (-3*ell b):=by rw [←Real.exp_add];congr 1;ring
    change _=Real.sin b.1*(Real.exp (-5*ell b)*a b);rw [w];ring
  change roundAreaIntegral (fun b=>Real.exp (-3*ell b)*j b)= -3*roundAreaIntegral (fun b=>Real.exp (-5*ell b)*a b)
  linarith only [sh,se,work]

end
end Ericksen.Plane.Dilation
