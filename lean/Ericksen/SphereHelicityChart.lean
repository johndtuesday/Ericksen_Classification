import Ericksen.DirectorAngularDivergence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
open private Ericksen.Plane.radius_differential from Ericksen.SphericalNormLaplacian

/-- At a centered unit-shell mark, the angular flux pushes forward to the
physical sphere-tangent field multiplied by the positive-chart area density. -/
theorem director_angular_push (e : V → V) (Y : Generator 1) (U : Mat) (ω : ℝ)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (z : ℝ×ℝ) :
    let S:=regularShellMark 0 U
    fderiv ℝ S z (angularQuotientFlux e 0 U ω z)=Real.sin z.1 • directorSphereField Y e (S z) := by
  intro S
  let x:=S z;let V₀:=directorSphereField Y e x
  let B : Mat:=fun i=>shellUnitRow U i z
  let a:=Real.sin z.1
  have row : x=B 0:=by simp [x,S,B,shellUnitRow,regularShellMark,shellPoint]
  have gram : B.transpose*B=1:=polar_directions_orthogonal U ort z.1 z.2
  have ⟨one,rad⟩:=director_shell_radial_read e U ort z
  change normRadius x=1 at one;change along e normRadius x=dot x (e x) at rad
  have pos : 0<normRadius x:=by rw [one];norm_num
  have yr:=director_radius_rate Y center pos
  have radial : dot x V₀=0:=by
    change fderiv ℝ normRadius x (Y.field x)=normRadius x at yr
    rw [(Ericksen.Plane.radius_differential pos).fderiv,one] at yr
    simp only [inv_one,one_smul,axisForm_apply] at yr
    change dotProduct x (normRadius x • e x-along e normRadius x • Y.field x)=0
    rw [one,one_smul,dotProduct_sub,dotProduct_smul]
    change dot x (e x)-along e normRadius x*dot x (Y.field x)=0
    rw [yr,rad];ring
  have expand : V₀=dot (B 1) V₀ • B 1+dot (B 2) V₀ • B 2:=by
    have all : B.transpose.mulVec (B.mulVec V₀)=V₀:=by rw [mulVec_mulVec,gram,one_mulVec]
    have drop : dot (B 0) V₀=0:=row ▸ radial
    ext j
    have v:=congrFun all j
    change ∑ i,B i j*dot (B i) V₀=V₀ j at v
    simp only [Fin.sum_univ_three,drop,mul_zero,zero_add] at v
    simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using v.symm
  let D:=fderiv ℝ S z
  have ds:=(regular_shell_mark_smooth 0 U).differentiable (by decide) z
  obtain ⟨v1,v2,_⟩:=shell_flux_coordinate_jets 0 U z.1 z.2
  have s1:HasDerivAt (fun t : ℝ=>(t,z.2)) (1,0) z.1:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have s2:HasDerivAt (fun t : ℝ=>(z.1,t)) (0,1) z.2:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have jet : HasFDerivAt S D z:=ds.hasFDerivAt
  have jm : HasDerivAt (fun t=>S (t,z.2)) (D (1,0)) z.1:=jet.comp_hasDerivAt_of_eq z.1 s1 rfl
  have jn : HasDerivAt (fun t=>S (z.1,t)) (D (0,1)) z.2:=jet.comp_hasDerivAt_of_eq z.2 s2 rfl
  have m : D (1,0)=B 1:=jm.unique v1
  have n : D (0,1)=a • B 2:=jn.unique v2
  have pair (b c : ℝ) : D (b,c)=b • B 1+c • a • B 2:=by
    rw [show (b,c)=b • ((1,0):ℝ×ℝ)+c • (0,1) by ext <;> simp,map_add,map_smul,map_smul,m,n]
  rw [director_shell_flux_read e Y U ω center ort det spin z]
  change D (a*dot (B 1) V₀,dot (B 2) V₀)=a • V₀
  rw [pair];conv_rhs => rw [expand]
  module

/-- The nonlinear helicity equation in the two actual angular coordinates.
The density multiplies both the tangent velocity and the transport weight. -/
theorem director_angular_helicity (e : V → V) (Y : Generator 1) (U : Mat) (ω : ℝ)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (z : ℝ×ℝ)
    (reg : ContDiffAt ℝ 2 e (regularShellMark 0 U z))
    (unit : (fun y=>dot (e y) (e y)) =ᶠ[𝓝 (regularShellMark 0 U z)] fun _=>1)
    (bal : ∃ p,pressureBalances (Tilt.tensor e e) p (regularShellMark 0 U z))
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 (regularShellMark 0 U z)] fun y=>Y.rotation (e y)) :
    let S:=regularShellMark 0 U;let x:=S z;let h:=directorHelicity e ∘ S
    fderiv ℝ h z (angularQuotientFlux e 0 U ω z)=
      (Real.sin z.1*(dot x (e x)-2*vectorDiv e x))*h z := by
  intro S x h
  let H:=fun y=>normRadius y*directorHelicity e y
  have ⟨one,rad⟩:=director_shell_radial_read e U ort z
  change normRadius x=1 at one;change along e normRadius x=dot x (e x) at rad
  have pos : 0<normRadius x:=by rw [one];norm_num
  have dh : DifferentiableAt ℝ H x:=(Ericksen.Plane.radius_differential pos).differentiableAt.mul
    ((director_helicity_regular reg).differentiableAt le_rfl)
  have funEq : h=H ∘ S:=by
    funext w;change directorHelicity e (S w)=normRadius (S w)*directorHelicity e (S w)
    rw [(director_shell_radial_read e U ort w).1,one_mul]
  have transport := (director_sphere_helicity Y center reg unit bal moves pos).2.2
  change fderiv ℝ H x (directorSphereField Y e x)=(along e normRadius x-2*normRadius x*vectorDiv e x)*H x at transport
  rw [one,rad] at transport
  rw [funEq,fderiv_comp z dh ((regular_shell_mark_smooth 0 U).differentiable (by decide) z),
    ContinuousLinearMap.comp_apply,director_angular_push e Y U ω center ort det spin z,map_smul]
  change Real.sin z.1*fderiv ℝ H x (directorSphereField Y e x)=_*H x
  rw [transport];ring

end
end Ericksen.Plane.Dilation
