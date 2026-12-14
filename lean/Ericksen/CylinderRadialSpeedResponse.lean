import Ericksen.RotationSpeedEikonal

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearize the scalar eikonal at a cylindrical block. Only the derivative
of its radial cofactor survives alongside the corrected radial speed derivative. -/
theorem radial_eikonal_derivative {S : Set E} {o u : E} (hu : u∈idealTangent S o)
    (B N P Q X Y : E → ℝ) (G L b c : ℝ)
    (aB : AnalyticAt ℝ B o) (aN : AnalyticAt ℝ N o) (aP : AnalyticAt ℝ P o) (aQ : AnalyticAt ℝ Q o)
    (aX : AnalyticAt ℝ X o) (aY : AnalyticAt ℝ Y o)
    (eq : (fun z => G*(N z*X z*X z+P z*X z*Y z+Q z*Y z*Y z)) =ᶠ[𝓝[S] o] fun z => L*B z)
    (mass : G*b^2*c≠0) (balance : G*(b*c)*(2*b)^2=L*b)
    (base : N o=b*c) (cross : P o=0) (rad : X o=2*b) (ax : Y o=0)
    (dN : fderiv ℝ N o u=c*fderiv ℝ B o u) : fderiv ℝ X o u=0 := by
  have an := (((aN.mul aX).mul aX).add ((aP.mul aX).mul aY)).add ((aQ.mul aY).mul aY)
  have h := scalar_tangent_identity hu (analyticAt_const.mul an) (analyticAt_const.mul aB) eq
  let n := aN.differentiableAt.hasFDerivAt
  let x := aX.differentiableAt.hasFDerivAt
  let y := aY.differentiableAt.hasFDerivAt
  have lhs := (((((n.mul x).mul x).add ((aP.differentiableAt.hasFDerivAt.mul x).mul y)).add
    ((aQ.differentiableAt.hasFDerivAt.mul y).mul y)).const_mul G).fderiv
  have rhs := (aB.differentiableAt.hasFDerivAt.const_mul L).fderiv
  change fderiv ℝ (fun z => G*(N z*X z*X z+P z*X z*Y z+Q z*Y z*Y z)) o u=fderiv ℝ (fun z => L*B z) o u at h
  rw [lhs,rhs] at h
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Pi.mul_apply,Pi.add_apply,base,cross,rad,ax,dN] at h
  have nb : b≠0 := by intro e; simp [e] at mass
  have cal : L=4*G*b^2*c := by
    apply mul_right_cancel₀ nb
    linear_combination -balance
  rw [cal] at h
  apply (mul_eq_zero.mp (show G*b^2*c*fderiv ℝ X o u=0 by linear_combination h/4)).resolve_left mass

/-- Scalar form of the orbit-radius equation after fixing the adjugate entries. -/
theorem state_eikonal_scalar {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    let C := cylindricalMatrix d G x
    let U := speedCovector d G x
    G*((C 1 1*C 2 2-C 1 2*C 2 1)*U 0*U 0+
      ((C 0 1*C 1 2-C 0 2*C 1 1)+(C 1 0*C 2 1-C 1 1*C 2 0))*U 0*U 2+
      (C 0 0*C 1 1-C 0 1*C 1 0)*U 2*U 2)=4*H*(∏ i,d i)*C 1 1 := by
  intro C U
  have h := actual_speed_eikonal pos inj mem
  change G*dotProduct U (C.adjugate.mulVec U)=_ at h
  have shape : U=![U 0,0,U 2] := by funext i; fin_cases i <;> rfl
  conv at h => lhs; rw [shape,meridian_adjugate_form]
  simpa only [pow_two,mul_assoc] using h

/-- At an actual stationary mixed block the corrected radial reading
R(Cθθ)+2 Cθθ has zero variation on every ideal-tangent vector. -/
theorem mixed_first_radial_residual {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (nb : b≠0) (nc : c≠0)
    (K : ℝ) (u : idealTangent (actualLocus d G H k l) o) : fderiv ℝ (radialResidual d G K 0) o u.val=0 := by
  let T := fun (i j : Fin 3) x => stateStrain d G i j x
  let B := T 1 1
  let N := T 1 1*T 2 2-T 1 2*T 2 1
  let P := (T 0 1*T 1 2-T 0 2*T 1 1)+(T 1 0*T 2 1-T 1 1*T 2 0)
  let Q := T 0 0*T 1 1-T 0 1*T 1 0
  let X := fun x => 2*B x+lieReading B (stateField d G 0) x
  let Y := lieReading B (stateField d G 1)
  let L := 4*H*(∏ i,d i)
  have ta (i j : Fin 3) : AnalyticAt ℝ (T i j) o := scalar_poly_analytic _ _
  have na := ((ta 1 1).mul (ta 2 2)).sub ((ta 1 2).mul (ta 2 1))
  have pa := (((ta 0 1).mul (ta 1 2)).sub ((ta 0 2).mul (ta 1 1))).add
    (((ta 1 0).mul (ta 2 1)).sub ((ta 1 1).mul (ta 2 0)))
  have qa := ((ta 0 0).mul (ta 1 1)).sub ((ta 0 1).mul (ta 1 0))
  have rb := lieReading_analytic (ta 1 1) (state_field_analytic d G 0 o)
  have za := lieReading_analytic (ta 1 1) (state_field_analytic d G 1 o)
  have ent (i j : Fin 3) : T i j o=mixedStrainBlock a b h c i j := congrArg (fun M : Mat => M i j) block
  have enN : N o=b*c := by simp [N,ent,mixedStrainBlock]
  have enP : P o=0 := by simp [P,ent,mixedStrainBlock]
  have enX : X o=2*b := by simp [X,B,lieReading,rf,ent,mixedStrainBlock]
  have enY : Y o=0 := by simp [Y,lieReading,zf]
  have eq : (fun z => G*(N z*X z*X z+P z*X z*Y z+Q z*Y z*Y z)) =ᶠ[𝓝[actualLocus d G H k l] o] fun z => L*B z := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact state_eikonal_scalar pos inj hx
  have eq0 := eq.self_of_nhdsWithin mem
  change G*(N o*X o*X o+P o*X o*Y o+Q o*Y o*Y o)=L*T 1 1 o at eq0
  rw [enN,enX,enP,enY,ent] at eq0
  have bal : G*(b*c)*(2*b)^2=L*b := by simpa [mixedStrainBlock,pow_two,mul_assoc] using eq0
  obtain ⟨W,sk,com⟩ := physical_strain_commutator pos inj mem u.property
  have zz := (block_commutator_entries a b h c W sk).2.1
  rw [block] at com
  rw [←com] at zz
  have dn : fderiv ℝ N o u.val=c*fderiv ℝ B o u.val := by
    change fderiv ℝ (fun x => T 1 1 x*T 2 2 x-T 1 2 x*T 2 1 x) o u.val=_
    rw [(((ta 1 1).differentiableAt.hasFDerivAt.mul (ta 2 2).differentiableAt.hasFDerivAt).sub
      ((ta 1 2).differentiableAt.hasFDerivAt.mul (ta 2 1).differentiableAt.hasFDerivAt)).fderiv]
    change fderiv ℝ (T 2 2) o u.val=0 at zz
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ent,mixedStrainBlock,zz,B]; simp
  have ng : G≠0 := by
    obtain ⟨_,s,_,_,_,ns,_,sg,_⟩ := mem
    exact sg ▸ fun e => ns (dotProduct_self_eq_zero.mp e)
  have hz := radial_eikonal_derivative u.property B N P Q X Y G L b c (ta 1 1) na pa qa
    ((analyticAt_const.mul (ta 1 1)).add rb) za eq (mul_ne_zero (mul_ne_zero ng (pow_ne_zero _ nb)) nc)
    bal enN enP enX enY dn
  have same : radialResidual d G K 0=X := funext fun x => add_comm _ _
  rwa [same]

end
end Ericksen.Plane.CylinderModes
