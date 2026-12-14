import Ericksen.RegularSphereLaplacian

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A Cartesian vector derivative in a fixed direction on the angular plane. -/
def angularRow (h : ℝ×ℝ→V) (e : ℝ×ℝ) (z : ℝ×ℝ) := fderiv ℝ h z e

/-- Differentiating a first angular row gives the second Fréchet derivative
evaluated on the two indicated (constant) angular directions. -/
theorem angular_row_jet (h : ℝ×ℝ→V) (z e : ℝ×ℝ) (reg : ContDiffAt ℝ 2 h z) :
    HasFDerivAt (angularRow h e) ((fderiv ℝ (fderiv ℝ h) z).flip e) z := by
  exact ((reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).hasFDerivAt.clm_apply
    (hasFDerivAt_const e z) |>.congr_fderiv (by apply ContinuousLinearMap.ext;intro u;simp [ContinuousLinearMap.comp_apply])

/-- The derivative of the Euclidean dot product of two vector curves. -/
theorem sphere_pairing_jet {h g : ℝ→V} {v w : V} {t : ℝ} (a : HasDerivAt h v t) (b : HasDerivAt g w t) :
    HasDerivAt (fun u=>dot (h u) (g u)) (dot v (g t)+dot (h t) w) t := by
  have e:=HasDerivAt.sum (u:=Finset.univ) (fun j _=>((hasDerivAt_pi.mp a) j).mul ((hasDerivAt_pi.mp b) j))
  simpa only [dot,Finset.sum_add_distrib] using e

/-- The meridional current is weighted by the area Jacobian. The longitude
current uses the physical unit-azimuth derivative E so it extends across both poles. -/
def sphereWorkFlux (D : Generator 1) (ω : ℝ) (h E : ℝ×ℝ→V) (z : ℝ×ℝ) : ℝ×ℝ :=
  let T:=angularRow h (1,0) z;let P:=angularRow h (0,1) z
  let m:=D.rotation (h z)-ω • P;let S:=Real.sin z.1
  (S*dot T m,dot (E z) m+(ω/2)*(S*(dot T T-2*dot (h z) (h z)-dot m m)+dot (E z) P))

/-- The scalar energy identity in terms of the two angular Hessian rows,
before taking any integrals. The same mixed row enters both flux derivatives. -/
theorem sphere_work_flux_algebra (D : Generator 1) (ω S C : ℝ) (ns : S≠0)
    (h T P TT TP PP : V) :
    let m:=D.rotation h-ω • P
    let mt:=D.rotation T-ω • TP
    let mp:=D.rotation P-ω • PP
    let L:=TT+(C/S) • T+(S^2)⁻¹ • PP+(2:ℝ) • h+D.rotation m-ω • mp+(3:ℝ) • m
    C*dot T m+S*(dot TT m+dot T mt)+
      (S⁻¹*(dot PP m+dot P mp)+(ω/2)*(S*((dot TP T+dot T TP)-2*(dot P h+dot h P)-
        (dot mp m+dot m mp))+S⁻¹*(dot PP P+dot P PP)))=
      S*(dot L m-3*dot m m) := by
  intro m mt mp L
  have sk (v : V) : dotProduct v (D.rotation v)=0:=by
    have b:=D.skew v v;change dotProduct _ _+dotProduct _ _=0 at b
    rw [dotProduct_comm (D.rotation v)] at b;linarith
  have aux : dotProduct h m= -ω*dotProduct h P:=by simp [m,dotProduct_sub,dotProduct_smul,sk]
  have doteq : dot=fun (v w : V)=>dotProduct v w:=rfl
  simp only [L,mt,mp,doteq,add_dotProduct,sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (D.rotation m),aux,sk,sk,sk,
    dotProduct_comm TP T,dotProduct_comm P h,dotProduct_comm PP P,dotProduct_comm (D.rotation P) m,dotProduct_comm PP m]
  field_simp [ns];ring

/-- The actual first and second meridional and azimuthal derivatives of an
angular vector profile can be read directly from its Cartesian two-variable jets. -/
theorem sphere_coordinate_rows (h : ℝ×ℝ→V) (s t : ℝ) (reg : ContDiffAt ℝ 2 h (s,t)) :
    let z:=(s,t);let TT:=angularRow (angularRow h (1,0)) (1,0) z
    let PP:=angularRow (angularRow h (0,1)) (0,1) z
    deriv (fun u=>h (u,t)) s=angularRow h (1,0) z ∧ deriv (fun u=>h (s,u)) t=angularRow h (0,1) z ∧
      deriv (deriv (fun u=>h (u,t))) s=TT ∧ deriv (deriv (fun u=>h (s,u))) t=PP := by
  intro z TT PP
  have mer (u):HasDerivAt (fun v : ℝ=>(v,t)) (1,0) u:=(hasDerivAt_id u).prodMk (hasDerivAt_const u t)
  have azi (u):HasDerivAt (fun v : ℝ=>(s,v)) (0,1) u:=(hasDerivAt_const u s).prodMk (hasDerivAt_id u)
  have hm : deriv (fun u=>h (u,t)) =ᶠ[𝓝 s] fun u=>angularRow h (1,0) (u,t):=
    ((mer s).continuousAt.tendsto.eventually (reg.eventually (by norm_num))).mono fun u hu=>((hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u (mer u)).deriv
  have hp : deriv (fun u=>h (s,u)) =ᶠ[𝓝 t] fun u=>angularRow h (0,1) (s,u):=
    ((azi t).continuousAt.tendsto.eventually (reg.eventually (by norm_num))).mono fun u hu=>((hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u (azi u)).deriv
  have dt : DifferentiableAt ℝ (angularRow h (1,0)) (s,t):=(angular_row_jet h z _ reg).differentiableAt
  have dp : DifferentiableAt ℝ (angularRow h (0,1)) (s,t):=(angular_row_jet h z _ reg).differentiableAt
  have dt':=dt.hasFDerivAt.comp_hasDerivAt s (mer s)
  have dp':=dp.hasFDerivAt.comp_hasDerivAt t (azi t)
  exact ⟨hm.self_of_nhds,hp.self_of_nhds,hm.deriv_eq.trans dt'.deriv,hp.deriv_eq.trans dp'.deriv⟩

end
end Ericksen.Plane.Dilation
