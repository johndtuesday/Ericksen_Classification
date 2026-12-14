import Ericksen.RegularPressureRigidity
import Ericksen.PlacedMeridianScales

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Joint Cartesian smoothness of the spinning chart includes the poles.
Invertibility is a separate condition on its Jacobian. -/
theorem spin_chart_smooth (q : V) (U : Mat) (g : ℝ) : ContDiff ℝ 2 (spinShellChart q U g) := by
  have c (i : Fin 3) : ContDiff ℝ 2 (fun x : V=>x i):=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).contDiff
  have r:=(Real.contDiff_exp.comp (c 0)).mul (Real.contDiff_sin.comp (c 1))
  have a:=(c 2).add ((contDiff_const (c:=g)).mul (c 0))
  have h:=(Real.contDiff_exp.comp (c 0)).mul (Real.contDiff_cos.comp (c 1))
  have d : ContDiff ℝ 2 (fun x : V=>cyl (Real.exp (x 0)*Real.sin (x 1)) (x 2+g*x 0) (Real.exp (x 0)*Real.cos (x 1))):=by
    apply contDiff_pi.mpr;intro i;fin_cases i
    · exact r.mul (Real.contDiff_cos.comp a)
    · exact r.mul (Real.contDiff_sin.comp a)
    · exact h
  exact contDiff_const.add ((Cartesian.linear U).contDiff.comp d)

/-- The first parameter of the spinning chart is the actual centered
log radius. The identity holds also on singular polar rays. -/
theorem spin_chart_radius (q : V) (U : Mat) (g : ℝ) (o : U.transpose*U=1) (v : V) :
    coneRadius q (spinShellChart q U g v)=Real.exp (v 0) ∧
    centeredLogRadius q (spinShellChart q U g v)=v 0 := by
  have h:=spin_shell_position q U g (v 0) (v 1,v 2)
  change spinShellChart q U g v=_ at h
  rw [h];have e:=(cone_radius_ray q (Real.exp_pos (v 0)) _ (polar_directions_orthogonal U o (v 1) (v 2+g*v 0))).1
  exact ⟨e,by unfold centeredLogRadius;rw [e,Real.log_exp]⟩

/-- Every point off the chosen axis has a spin-chart representative of
strictly interior colatitude, for any signed speed and translated center. -/
theorem spin_chart_off_axis (q x : V) (U : Mat) (g : ℝ) (o : U.transpose*U=1)
    (off : (U.transpose.mulVec (x-q) 0)^2+(U.transpose.mulVec (x-q) 1)^2>0) :
    ∃ v : V,v 1∈Ioo 0 Real.pi ∧ spinShellChart q U g v=x := by
  let y:=U.transpose.mulVec (x-q)
  obtain ⟨w,hr,hu,h⟩:=off_axis_spherical_parameters y off
  let a:=Real.arccos (w 2)
  have ha : a∈Ioo 0 Real.pi:=⟨Real.arccos_pos.mpr hu.2,lt_of_le_of_ne (Real.arccos_le_pi _) (fun e=>(not_le_of_gt hu.1) (Real.arccos_eq_pi.mp e))⟩
  let t:=Real.log (w 0)
  refine ⟨![t,a,w 1-g*t],ha,?_⟩
  have eq : U.mulVec y=x-q:=by dsimp [y];rw [mulVec_mulVec,mul_eq_one_comm.mp o,one_mulVec]
  have cz : Real.cos a=w 2:=Real.cos_arccos hu.1.le hu.2.le
  suffices spinShellChart q U g ![t,a,w 1-g*t]=q+U.mulVec (angularSphere w) by rw [←h,eq] at this;simpa using this
  simp [spinShellChart,angularSphere,t,Real.exp_log hr,a,Real.sin_arccos,Real.cos_arccos hu.1.le hu.2.le]

/-- Translating time in spin coordinates gives exactly the physical
proper-similarity flow through the original Cartesian point, at every time. -/
theorem spin_chart_time_add (Y : Generator 1) (q : V) (U : Mat) (g s t : ℝ) (b : ℝ×ℝ)
    (cy : Y.field q=0) (o : U.transpose*U=1) (d : U.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) :
    properRay Y q (spinShellChart q U g ![s,b.1,b.2]) t=spinShellChart q U g ![t+s,b.1,b.2] := by
  apply proper_trajectory_unique Y q cy isOpen_univ isPreconnected_univ (mem_univ 0)
    (a:=properRay Y q (spinShellChart q U g ![s,b.1,b.2])) (b:=fun t=>spinShellChart q U g ![t+s,b.1,b.2]) _ _ _ (mem_univ t)
  · exact fun t _=>(proper_ray_time Y q _ cy t).2
  · intro t _;simpa only [Function.comp_def,one_smul] using (spin_shell_time Y q U g (t+s) b cy o d sg).scomp t ((hasDerivAt_id t).add_const s)
  · simp only [zero_add,(proper_ray_time Y q _ cy 0).1]

/-- A germ of an angular section identity propagates to a full space-time
germ under Cartesian differential matching. Longitude lifts may be chosen locally. -/
theorem propagate_angular_section (G : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ) (b : ℝ×ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (u : ℝ×ℝ→ℝ) (M : ℝ×ℝ→ℝ×ℝ)
    (sect : ∀ᶠ a in 𝓝 b,G (regularShellMark p T a)=spinShellChart q U g ![u a,(M a).1,(M a).2])
    (law : ∀ᶠ y in 𝓝 (regularShellMark p T b),DifferentiableAt ℝ G y ∧ fderiv ℝ G y (D.field y)=Y.field (G y)) :
    G ∘ spinShellChart p T c =ᶠ[𝓝 (![0,b.1,b.2] : V)] spinShellChart q U g ∘ angularLift u M := by
  let v : V:=![0,b.1,b.2]
  let A:=fun w : V=>(w 1,w 2)
  have ca : Continuous A:=(continuous_apply 1).prodMk (continuous_apply 2)
  have ctr := ((regular_shell_mark_smooth p T).continuous.comp ca).prodMk (continuous_apply 0)
  have near:=ctr.continuousAt (x:=v) |>.tendsto
  have flow:=proper_flow_match D Y p q cd cy G _ law
  filter_upwards [near.eventually flow,ca.continuousAt.tendsto.eventually sect] with w hw h
  have src:=spin_chart_time_add D p T c 0 (w 0) (A w) cd ot dt sc
  rw [spin_shell_zero,add_zero] at src
  change G (properRay D p (regularShellMark p T (A w)) (w 0))=properRay Y q (G (regularShellMark p T (A w))) (w 0) at hw
  rw [src,h,spin_chart_time_add Y q U g (u (A w)) (w 0) (M (A w)) cy ou du sg] at hw
  exact hw

end
end Ericksen.Plane.Dilation
