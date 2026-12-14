import Ericksen.PhysicalWorkPlane
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Plane.CylinderModes
noncomputable section

/-- An analytic scalar reading with constant logarithmic transport in
two clocks satisfies the exponential product formula, even at a zero
initial value. Only the corresponding local derivative equations enter. -/
theorem analytic_clock_exponential {H K : ℝ × ℝ → ℝ} (a b : ℝ) (an : ∀ p,AnalyticAt ℝ H p)
    (same : H =ᶠ[𝓝 0] K) (law : ∀ᶠ p in 𝓝 0,HasDerivAt (fun s=>K (s,p.2)) (a*K p) p.1 ∧
      HasDerivAt (fun t=>K (p.1,t)) (b*K p) p.2) (p : ℝ × ℝ) :
    H p=H 0*Real.exp (a*p.1+b*p.2) := by
  have sol:=analytic_clock_continuation (A:=fun q=>a*H q) (B:=fun q=>b*H q) an
    (fun q=>analyticAt_const.mul (an q)) (fun q=>analyticAt_const.mul (an q)) same
    (by filter_upwards [same,law] with q e h;simpa only [e] using h)
  have line (u : ℝ → ℝ) (c : ℝ) (h : ∀ t,HasDerivAt u (c*u t) t) (t : ℝ) : u t=u 0*Real.exp (c*t) := by
    have model (s : ℝ) : HasDerivAt (fun v=>u 0*Real.exp (c*v)) (c*(u 0*Real.exp (c*s))) s := by
      convert (((hasDerivAt_id s).const_mul c).exp.const_mul (u 0)) using 1
      simp
      ring
    exact connected_ode_agreement (F:=fun z : ℝ=>c*z) (contDiff_const.mul contDiff_id) isOpen_univ
      isPreconnected_univ (s:=0) (mem_univ _) (f:=u) (g:=fun v=>u 0*Real.exp (c*v)) (by simp)
      (fun v _=>h v) (fun v _=>model v) (mem_univ t)
  have first:=line (fun s=>H (s,0)) a (fun s=>(sol (s,0)).1) p.1
  have second:=line (fun t=>H (p.1,t)) b (fun t=>(sol (p.1,t)).2) p.2
  rw [Real.exp_add,← mul_assoc]
  exact second.trans (congrArg (fun v=>v*Real.exp (b*p.2)) first)

/-- The signed physical speed product on the analytic plane is its
initial product times the exponential of the two marked pressure rates. -/
theorem physical_work_plane_product {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) (p : ℝ × ℝ) :
    let o:=F.base.coords
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X o)
    (∏ i,(S p).2 i)=(∏ i,netSpeed L X i o)*Real.exp (netAxisRate L X γ 0 o*p.1+netAxisRate L X γ 1 o*p.2) := by
  let o:=F.base.coords
  let A:=fun i=>netAxisRate L X γ i o
  let S:=workParameterPlane pos inj γ (physicalWorkLift L X o)
  let C:=principalClockPoint o (X o) A
  let P:=fun y=>∏ i,netSpeed L X i y
  let H:=fun p=>(∏ i,(S p).2 i)
  have an (p : ℝ × ℝ) : AnalyticAt ℝ H p := by
    have h:=analyticAt_snd.comp (work_parameter_plane_analytic pos inj γ (physicalWorkLift L X o) p)
    simpa only [H,Fin.prod_univ_three] using
      (((analyticAt_pi_iff.mp h 0).mul (analyticAt_pi_iff.mp h 1)).mul (analyticAt_pi_iff.mp h 2))
  have same : H =ᶠ[𝓝 0] (fun p=>P (C p)) :=
    (physical_work_plane_continuation pos inj net law).1.mono fun q e=>congrArg (fun z : Vec 6 × V=>∏ i,z.2 i) e
  have zero : H 0=P o := by simpa only [C,principal_clock_point_zero] using same.self_of_nhds
  change H p=P o*Real.exp (A 0*p.1+A 1*p.2)
  rw [← zero]
  apply analytic_clock_exponential (A 0) (A 1) an same _ p
  have inputs := (principal_clock_point_tendsto o (X o) A).eventually
    ((net.2.2.2.and law).and (physical_speed_product_transport inj net law))
  filter_upwards [inputs,physical_clock_derivatives inj net law] with q data clocks
  have reg (i) : DifferentiableAt ℝ (netSpeed L X i) (C q) :=
    ((data.1.1.1 i).differentiableAt (by decide)).exp.mul (differentiableAt_pi.mp data.1.2.1 i)
  have dp : DifferentiableAt ℝ P (C q) := by
    simpa only [P,Fin.prod_univ_three] using ((reg 0).mul (reg 1)).mul (reg 2)
  have along0:=dp.hasFDerivAt.comp_hasDerivAt _ clocks.1
  have along1:=dp.hasFDerivAt.comp_hasDerivAt _ clocks.2
  have transport (i : Fin 3) : fderiv ℝ P (C q) (netComponentField X i (C q))=A i*P (C q) := by
    simpa only [A,netAxisRate,neg_add_rev,sub_eq_add_neg,add_comm] using data.2 i
  exact ⟨(transport 0) ▸ along0,(transport 1) ▸ along1⟩

/-- Positive marked speeds stay strictly positive at every finite pair of
parameters. The argument crosses neither a pole nor a speed-zero divisor. -/
theorem physical_work_plane_positive {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) (p : ℝ × ℝ) (i : Fin 3) :
    0<(workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords) p).2 i := by
  let S:=workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords)
  have product (q) : 0<∏ j,(S q).2 j := by
    rw [show (∏ j,(S q).2 j)=_ from physical_work_plane_product pos inj net law q]
    exact mul_pos (Finset.prod_pos fun j _=>initial j) (Real.exp_pos _)
  have at0 : 0<(S 0).2 i := by simpa [S,workParameterPlane,work_lift_flow_zero,physicalWorkLift] using initial i
  have cont : Continuous (fun q=>(S q).2 i) := continuous_iff_continuousAt.mpr
    fun q=>(continuous_apply i).continuousAt.comp (continuousAt_snd.comp
      (work_parameter_plane_analytic pos inj γ _ q).continuousAt)
  by_contra! bad
  obtain ⟨q,hq⟩:=intermediate_value_univ p 0 cont ⟨bad,at0.le⟩
  exact ((Finset.prod_ne_zero_iff.mp (product q).ne') i (Finset.mem_univ i)) hq
end
end Ericksen.OneTwist
