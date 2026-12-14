import Ericksen.RegularAngularFrame

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The scalar product of two C¹ Cartesian vector fields is C¹ on the
parameter plane, with its ordinary Euclidean pairing. -/
theorem sphere_pairing_regular {h g : ℝ×ℝ→V} {z : ℝ×ℝ}
    (a : ContDiffAt ℝ 1 h z) (b : ContDiffAt ℝ 1 g z) : ContDiffAt ℝ 1 (fun y=>dot (h y) (g y)) z :=
  ContDiffAt.sum fun i _=>(contDiffAt_pi.mp a i).mul (contDiffAt_pi.mp b i)

/-- Both components of the regularized angular current are C¹ all the way
to the two poles for a C² profile and a C¹ physical unit-azimuth reading. -/
theorem sphere_work_flux_regular (D : Generator 1) (ω : ℝ) (h E : ℝ×ℝ→V) (z : ℝ×ℝ)
    (reg : ContDiffAt ℝ 2 h z) (er : ContDiffAt ℝ 1 E z) : ContDiffAt ℝ 1 (sphereWorkFlux D ω h E) z := by
  have row (v : ℝ×ℝ) : ContDiffAt ℝ 1 (angularRow h v) z:=(reg.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  have dh:=reg.of_le (show (1:WithTop ℕ∞)≤2 by decide)
  have m:=((D.rotation.contDiff.contDiffAt.comp z dh).sub ((row (0,1)).const_smul ω))
  have s : ContDiffAt ℝ 1 (fun v : ℝ×ℝ=>Real.sin v.1) z:=Real.contDiff_sin.contDiffAt.comp z contDiffAt_fst
  exact (s.mul (sphere_pairing_regular (row (1,0)) m)).prodMk ((sphere_pairing_regular er m).add
    (contDiffAt_const.mul (s.mul (((sphere_pairing_regular (row (1,0)) (row (1,0))).sub (contDiffAt_const.mul (sphere_pairing_regular dh dh))).sub
      (sphere_pairing_regular m m)) |>.add (sphere_pairing_regular er (row (0,1))))) )

/-- On a nonpolar chart the divergence of the two explicit currents is the
round area Jacobian times the difference between Laplacian work and three
times the squared angular mismatch. -/
theorem sphere_work_current_divergence (D : Generator 1) (ω : ℝ) (h E : ℝ×ℝ→V) (z : ℝ×ℝ)
    (reg : ContDiffAt ℝ 2 h z) (er : ContDiffAt ℝ 1 E z) (ns : Real.sin z.1≠0)
    (unit : ∀ᶠ y in 𝓝 z,angularRow h (0,1) y=Real.sin y.1 • E y) :
    let H:=Function.curry h;let m:=angularMismatch D ω H z.1 z.2;let A:=angularMismatch D ω
    let L:=roundAngularLaplacian H z.1 z.2+2 • H z.1 z.2+A (A H) z.1 z.2+3 • m
    let J:=sphereWorkFlux D ω h E
    fderiv ℝ (fun y=>(J y).1) z (1,0)+fderiv ℝ (fun y=>(J y).2) z (0,1)=Real.sin z.1*(dot L m-3*dot m m) := by
  intro H m A L J
  let T:=angularRow h (1,0);let P:=angularRow h (0,1)
  let M:=fun y=>D.rotation (h y)-ω • P y
  let S:=Real.sin z.1;let C:=Real.cos z.1
  have mer : HasDerivAt (fun u : ℝ=>(u,z.2)) (1,0) z.1:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have azi : HasDerivAt (fun u : ℝ=>(z.1,u)) (0,1) z.2:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have df:=reg.differentiableAt (by decide)
  have ht:=df.hasFDerivAt.comp_hasDerivAt _ mer
  have hp:=df.hasFDerivAt.comp_hasDerivAt _ azi
  let TT:=angularRow T (1,0) z;let TP:=angularRow T (0,1) z;let PP:=angularRow P (0,1) z
  have rt:=angular_row_jet h z (1,0) reg
  have rp:=angular_row_jet h z (0,1) reg
  have tt:=rt.differentiableAt.hasFDerivAt.comp_hasDerivAt _ mer
  have tp:=rt.differentiableAt.hasFDerivAt.comp_hasDerivAt _ azi
  have pp:=rp.differentiableAt.hasFDerivAt.comp_hasDerivAt _ azi
  have pt:=rp.differentiableAt.hasFDerivAt.comp_hasDerivAt _ mer
  have sym : angularRow P (1,0) z=TP:=by
    dsimp only [angularRow,P,T,TP];rw [rp.fderiv,rt.fderiv]
    exact reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) _ _
  change HasDerivAt _ (angularRow P (1,0) z) _ at pt
  rw [sym] at pt
  let mt:=D.rotation (T z)-ω • TP;let mp:=D.rotation (P z)-ω • PP
  have a : HasDerivAt (fun u=>M (u,z.2)) mt z.1:=(D.rotation.hasFDerivAt.comp_hasDerivAt _ ht).sub (pt.const_smul ω)
  have b : HasDerivAt (fun u=>M (z.1,u)) mp z.2:=(D.rotation.hasFDerivAt.comp_hasDerivAt _ hp).sub (pp.const_smul ω)
  have d1:=((Real.hasDerivAt_sin z.1).mul (sphere_pairing_jet tt a)).deriv
  have d2:=(((sphere_pairing_jet pp b).const_mul S⁻¹).add
    ((((((sphere_pairing_jet tp tp).sub ((sphere_pairing_jet hp hp).const_mul 2)).sub (sphere_pairing_jet b b)).const_mul S).add
      ((sphere_pairing_jet pp pp).const_mul S⁻¹)).const_mul (ω/2))).deriv
  have ne : S≠0:=ns
  have same : (fun u=>(J (z.1,u)).2) =ᶠ[𝓝 z.2] fun u=>S⁻¹*dot (P (z.1,u)) (M (z.1,u))+
      ω/2*(S*(dot (T (z.1,u)) (T (z.1,u))-2*dot (h (z.1,u)) (h (z.1,u))-dot (M (z.1,u)) (M (z.1,u)))+
        S⁻¹*dot (P (z.1,u)) (P (z.1,u))) := by
    filter_upwards [azi.continuousAt.tendsto.eventually unit] with u hu
    have eq : E (z.1,u)=S⁻¹ • P (z.1,u):=by change P (z.1,u)=S • E (z.1,u) at hu;rw [hu,smul_smul,inv_mul_cancel₀ ne,one_smul]
    dsimp only [J,sphereWorkFlux];rw [eq]
    simp only [show dot=fun (v w : V)=>dotProduct v w from rfl,smul_dotProduct,smul_eq_mul];rfl
  have jf:=(sphere_work_flux_regular D ω h E z reg er).differentiableAt le_rfl
  have s1:=jf.fst.hasFDerivAt.comp_hasDerivAt _ mer
  have s2:=jf.snd.hasFDerivAt.comp_hasDerivAt _ azi
  obtain ⟨r1,r2,r3,r4⟩:=sphere_coordinate_rows h z.1 z.2 reg
  change deriv (Function.curry h z.1) z.2=P z at r2
  change deriv (deriv (Function.curry h z.1)) z.2=PP at r4
  have prof : m=M z:=by dsimp only [m,A,angularMismatch,H,Function.curry];rw [r2]
  have lap : L=TT+(C/S) • T z+(S^2)⁻¹ • PP+(2:ℝ) • h z+D.rotation (M z)-ω • mp+(3:ℝ) • M z:=by
    have sm:=(vector_slice_regularity H z.1 z.2 reg).2
    dsimp only [L,A];rw [angular_mismatch_square _ _ _ _ _ sm,prof]
    simp only [roundAngularLaplacian,H,Function.curry]
    rw [r1,r2,r3,r4];dsimp only [M,mp];rw [map_sub,map_smul]
    simp only [show (2:ℕ)=1+1 by decide,show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul]
    module
  rw [lap,prof,←s1.deriv,←s2.deriv]
  change deriv (fun u=>(J (u,z.2)).1) z.1+deriv (fun u=>(J (z.1,u)).2) z.2=_
  rw [same.deriv_eq]
  exact (congrArg₂ (·+·) d1 d2).trans (sphere_work_flux_algebra D ω S C ns (h z) (T z) (P z) TT TP PP)

end
end Ericksen.Plane.Dilation
