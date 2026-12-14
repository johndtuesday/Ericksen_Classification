import Ericksen.AngularPressureWeight

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

/-- Cartesian development of a co-rotating log-radius chart with signed
angular speed omega. Coordinates are time, colatitude and orbit longitude. -/
def spinShellChart (q : V) (U : Mat) (ω : ℝ) (v : V) : V :=
  q+U.mulVec (cyl (Real.exp (v 0)*Real.sin (v 1)) (v 2+ω*v 0) (Real.exp (v 0)*Real.cos (v 1)))

/-- At time zero the co-rotating chart is the actual Cartesian unit shell. -/
theorem spin_shell_zero (q : V) (U : Mat) (ω : ℝ) (z : ℝ×ℝ) :
    spinShellChart q U ω ![0,z.1,z.2]=regularShellMark q U z := by
  simp [spinShellChart,regularShellMark,shellPoint,polarDirections,cyl];rfl

/-- The signed Cartesian chart determinant equals exp(3t) sin(theta).
The angular drift drops out of the determinant even for nonzero spin. -/
theorem spin_shell_volume (q : V) (U : Mat) (ω : ℝ) (v : V) (det : U.det=1) :
    DifferentiableAt ℝ (spinShellChart q U ω) v ∧
    (jac (spinShellChart q U ω) v).det=Real.exp (3*v 0)*Real.sin (v 1) := by
  let r:=fun x : V=>Real.exp (x 0)*Real.sin (x 1)
  let φ:=fun x : V=>x 2+ω*x 0
  let h:=fun x : V=>Real.exp (x 0)*Real.cos (x 1)
  let C:=fun x=>cyl (r x) (φ x) (h x)
  have de:=(Real.hasDerivAt_exp _).comp_hasFDerivAt v (pr 0).hasFDerivAt
  have ds:=(Real.hasDerivAt_sin _).comp_hasFDerivAt v (pr 1).hasFDerivAt
  have dc:=(Real.hasDerivAt_cos _).comp_hasFDerivAt v (pr 1).hasFDerivAt
  have dr:=de.mul ds
  have da:=((pr 2).hasFDerivAt (x:=v)).add ((pr 0).hasFDerivAt.const_mul ω)
  have dh:=de.mul dc
  have dcyl : DifferentiableAt ℝ C v:=by
    apply differentiableAt_pi.mpr;intro i;fin_cases i
    · exact dr.differentiableAt.mul da.differentiableAt.cos
    · exact dr.differentiableAt.mul da.differentiableAt.sin
    · exact dh.differentiableAt
  have d:=(Cartesian.linear U).hasFDerivAt.comp v dcyl.hasFDerivAt
  have dq:=d.const_add q
  refine ⟨dq.differentiableAt,?_⟩
  have je : jac (spinShellChart q U ω) v=U*jac C v:=by
    calc
      _=jac (U.mulVec ∘ C) v:=by
        ext i j;exact congrFun (DFunLike.congr_fun (dq.fderiv.trans d.fderiv.symm) (basisVector j)) i
      _=_:=by rw [jac_comp _ _ _ (show DifferentiableAt ℝ U.mulVec (C v) from (Cartesian.linear U).differentiableAt) dcyl,jac_linear]
  have jc:=F3.cylJac r φ h v dr da dh
  rw [je,det_mul,det,one_mul,show jac C v=_ from jc,det_mul,F3.rotation_det,one_mul]
  simp [det_fin_three,pr,basisVector,r]
  rw [show (3:ℝ)*v 0=v 0+v 0+v 0 by ring,Real.exp_add,Real.exp_add]
  linear_combination (norm:=ring_nf) (Real.exp (v 0))^3*Real.sin (v 1)*(Real.sin_sq_add_cos_sq (v 1))

/-- Inverse conversion sends a target log radius to that radius plus u,
and sends its two orbit labels to M independently of the radius. -/
def angularLift (u : ℝ×ℝ→ℝ) (M : ℝ×ℝ→ℝ×ℝ) (v : V) : V :=
  ![v 0+u (v 1,v 2),(M (v 1,v 2)).1,(M (v 1,v 2)).2]

/-- The determinant of a differentiable orbit-label lift is exactly the
two-dimensional Frechet determinant of its label map. -/
theorem angular_lift_volume (u : ℝ×ℝ→ℝ) (M : ℝ×ℝ→ℝ×ℝ) (v : V)
    (du : DifferentiableAt ℝ u (v 1,v 2)) (dm : DifferentiableAt ℝ M (v 1,v 2)) :
    DifferentiableAt ℝ (angularLift u M) v ∧
    (jac (angularLift u M) v).det=(fderiv ℝ M (v 1,v 2)).det := by
  let a:=(pr 1).prod (pr 2)
  let L:=fderiv ℝ M (v 1,v 2)
  have d:=dm.hasFDerivAt.comp v a.hasFDerivAt
  have d0:=((pr 0).hasFDerivAt (x:=v)).add (du.hasFDerivAt.comp v a.hasFDerivAt)
  have d1:=(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp v d
  have d2:=(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp v d
  have dl : HasFDerivAt (angularLift u M) (ContinuousLinearMap.pi (![_,_,_] : Fin 3→V→L[ℝ]ℝ)) v:=
    hasFDerivAt_pi.mpr fun i=>by fin_cases i;exact d0;exact d1;exact d2
  refine ⟨dl.differentiableAt,?_⟩
  rw [show (fderiv ℝ M (v 1,v 2)).det=LinearMap.det L.toLinearMap from rfl,←LinearMap.det_toMatrix (Basis.finTwoProd ℝ)]
  simp [-LinearMap.det_toMatrix,jac,dl.fderiv,det_fin_three,det_fin_two,LinearMap.toMatrix_apply,Basis.coe_finTwoProd_repr,pr,basisVector,a,L]

/-- On a nonpolar chart germ of the physical inverse placement, unit
Cartesian determinant forces the oriented quotient-area density exp(-3u).
The full time-dependent germ is an explicit hypothesis. -/
theorem inverse_quotient_area (G : V→V) (p q : V) (T U : Mat) (c g : ℝ)
    (u : ℝ×ℝ→ℝ) (M : ℝ×ℝ→ℝ×ℝ) (z : ℝ×ℝ) (dt : T.det=1) (ds : U.det=1)
    (du : DifferentiableAt ℝ u z) (dm : DifferentiableAt ℝ M z)
    (dg : DifferentiableAt ℝ G (regularShellMark p T z)) (vol : (jac G (regularShellMark p T z)).det=1)
    (agree : G ∘ spinShellChart p T c =ᶠ[𝓝 (![0,z.1,z.2] : V)] spinShellChart q U g ∘ angularLift u M) :
    Real.sin (M z).1*(fderiv ℝ M z).det=Real.exp (-3*u z)*Real.sin z.1 := by
  let v : V:=![0,z.1,z.2]
  have dv:=angular_lift_volume u M v du dm
  have s:=spin_shell_volume p T c v dt
  have t:=spin_shell_volume q U g (angularLift u M v) ds
  have je : jac (G ∘ spinShellChart p T c) v=jac (spinShellChart q U g ∘ angularLift u M) v:=by
    ext i j;exact congrFun (DFunLike.congr_fun agree.fderiv_eq (basisVector j)) i
  have x : spinShellChart p T c v=regularShellMark p T z:=spin_shell_zero .. 
  rw [jac_comp _ _ _ (x.symm ▸ dg) s.1,jac_comp _ _ _ t.1 dv.1] at je
  have h:=congrArg Matrix.det je
  rw [det_mul,x,vol,one_mul,s.2,det_mul,t.2,dv.2] at h
  simp [v,angularLift] at h
  rw [show -3*u z=-(3*u z) by ring,Real.exp_neg]
  field_simp;linear_combination -h

end
end Ericksen.Plane.Dilation
