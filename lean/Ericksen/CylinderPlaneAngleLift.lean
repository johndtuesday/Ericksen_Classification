import Ericksen.PlaneCylinderAnalyticContinuation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- An angular lift that describes the radial line throughout an open
Cartesian region excludes the axis. At an axis point the derivative of the
angular identity would kill both independent Cartesian horizontal directions. -/
theorem angle_lift_excludes_axis {U : Set V} (op : IsOpen U) {θ : V→ℝ}
    (df : ∀ x∈U,DifferentiableAt ℝ θ x)
    (law : ∀ x∈U,Real.cos (θ x)*x 1-Real.sin (θ x)*x 0=0) {x : V} (hx : x∈U) :
    x 0≠0 ∨ x 1≠0 := by
  by_contra! ax
  let p (i : Fin 3):=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ)
  have h:=(df x hx).hasFDerivAt
  have der:=((h.cos.mul (p 1).hasFDerivAt).sub (h.sin.mul (p 0).hasFDerivAt))
  have loc : (fun y:V=>Real.cos (θ y)*y 1-Real.sin (θ y)*y 0) =ᶠ[𝓝 x] fun _=>0:=
    Filter.mem_of_superset (op.mem_nhds hx) fun y hy=>law y hy
  have eq:=der.unique ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq loc)
  have col (i:Fin 3):=DFunLike.congr_fun eq (basisVector i)
  have e:=col 0;have f:=col 1
  simp (config:={decide:=true}) [p,basisVector,ax.1,ax.2] at e f
  nlinarith [Real.sin_sq_add_cos_sq (θ x)]

/-- The actual second planar output gives a single real angular lift for
Family 2. Its signed radius is positive everywhere on the connected open
region containing a regular seed. The three resulting parameters reconstruct
the material and current developments throughout that region. -/
theorem cylinder_plane_global_lift {c : Chart} (g h : Motion) {α β γ : ℝ} (nz : α*β≠0)
    {U : Set V} (op : IsOpen U) (conn : IsPreconnected U) {v : V} (pos : 0<v 0)
    (sv : F3.source v∈U) (an : ∀ x∈U,AnalyticAt ℝ (placed c) (g.act x))
    (seed : let f:=Family.cylinderPlane α β γ nz
      ∀ᶠ t in 𝓝 v,placed c (g.act (F3.source t))=h.act (f.current t)) :
    ∃ L : V→V,∀ x∈U,ContinuousAt L x ∧ 0<L x 0 ∧ F3.source (L x)=x ∧
      placed c (g.act x)=h.act ((Family.cylinderPlane α β γ nz).current (L x)) := by
  let F:=h.undo ∘ placed c ∘ g.act
  let θ (x:V):=F x 1*β⁻¹
  let ρ (x:V):=Real.cos (θ x)*x 0+Real.sin (θ x)*x 1
  let L (x:V):V:=![ρ x,θ x,x 2]
  let f:=Family.cylinderPlane α β γ nz
  have ga (x:V):AnalyticAt ℝ g.act x:=((Cartesian.linear g.Q).analyticAt _).add analyticAt_const
  have af (x:V) (hx:x∈U) : AnalyticAt ℝ F x:=
    (((Cartesian.linear h.Q.transpose).analyticAt _).comp (analyticAt_id.sub analyticAt_const)).comp ((an x hx).comp (ga x))
  have comp (i : Fin 3) (x:V) : AnalyticAt ℝ (fun y:V=>y i) x:=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt _
  have ta (x:V) (hx:x∈U) : AnalyticAt ℝ θ x:=((comp 1 _).comp (af x hx)).mul analyticAt_const
  have cs (x:V) (hx:x∈U) : AnalyticAt ℝ (fun y=>Real.cos (θ y)) x:=(Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp (ta x hx)
  have sn (x:V) (hx:x∈U) : AnalyticAt ℝ (fun y=>Real.sin (θ y)) x:=(Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp (ta x hx)
  have ra (x:V) (hx:x∈U) : AnalyticAt ℝ ρ x:=((cs x hx).mul (comp 0 x)).add ((sn x hx).mul (comp 1 x))
  have la (x:V) (hx:x∈U) : AnalyticAt ℝ L x:=by
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact ra x hx
    · exact ta x hx
    · exact comp 2 x
  have back : ∀ᶠ t in 𝓝 v,F (F3.source t)=f.current t:=seed.mono fun t eq=>(congrArg h.undo eq).trans (h.undo_act _)
  have nb:=right_ne_zero_of_mul nz
  have ret : ∀ᶠ t in 𝓝 v,L (F3.source t)=t:=by
    filter_upwards [back] with t eq
    have angle : θ (F3.source t)=t 1:=by dsimp only [θ];rw [eq];change β*t 1*β⁻¹=t 1;field_simp
    have radius : ρ (F3.source t)=t 0:=by
      dsimp only [ρ];rw [angle];change Real.cos (t 1)*(t 0*Real.cos (t 1))+Real.sin (t 1)*(t 0*Real.sin (t 1))=t 0
      linear_combination t 0*(Real.sin_sq_add_cos_sq (t 1))
    ext i;fin_cases i
    · exact radius
    · exact angle
    · rfl
  have seedlaws : ∀ᶠ y in 𝓝 (F3.source v), F3.source (L y)=y ∧ f.current (L y)=F y:=by
    rw [←F3.source_map_nhds v pos,Filter.eventually_map]
    filter_upwards [ret,back] with t eq h;rw [eq,h];exact ⟨rfl,rfl⟩
  have circle : AnalyticOnNhd ℝ (F3.source ∘ L) U:=by
    intro x hx;apply AnalyticAt.comp _ (la x hx)
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact (comp 0 _).mul ((Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp (comp 1 _))
    · exact (comp 0 _).mul ((Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp (comp 1 _))
    · exact comp 2 _
  have plane : AnalyticOnNhd ℝ (f.current ∘ L) U:=by
    intro x hx;apply AnalyticAt.comp _ (la x hx);apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · simpa only [div_eq_mul_inv] using (analyticAt_const.mul ((comp 0 _).pow 2)).mul (analyticAt_const (v:=(2:ℝ)⁻¹))
    · exact analyticAt_const.mul (comp 1 _)
    · exact (show AnalyticAt ℝ (fun y:V=>y 2/(α*β)) _ from by simpa only [div_eq_mul_inv] using (comp 2 _).mul (analyticAt_const (v:=(α*β)⁻¹))).add (analyticAt_const.mul (comp 1 _))
  have left:=circle.eqOn_of_preconnected_of_eventuallyEq (g:=id) (fun _ _=>analyticAt_id) conn sv (seedlaws.mono fun _ h=>h.1)
  have right:=plane.eqOn_of_preconnected_of_eventuallyEq af conn sv (seedlaws.mono fun _ h=>h.2)
  have ray (x:V) (hx:x∈U) : ρ x*Real.cos (θ x)=x 0 ∧ ρ x*Real.sin (θ x)=x 1:=
    ⟨congrFun (left hx) 0,congrFun (left hx) 1⟩
  have nzr (x:V) (hx:x∈U) : ρ x≠0:=by
    have live:=angle_lift_excludes_axis op (fun y hy=>(ta y hy).differentiableAt) (fun y hy=>by rw [←(ray y hy).1,←(ray y hy).2];ring) hx
    intro zero
    have h:=ray x hx;rw [zero,zero_mul,zero_mul] at h
    exact live.elim (fun a=>a h.1.symm) (fun b=>b h.2.symm)
  have p₀ : 0<ρ (F3.source v):=by
    have eq:=congrFun ret.self_of_nhds 0;change ρ (F3.source v)=v 0 at eq;rwa [eq]
  refine ⟨L,fun x hx=>⟨(la x hx).continuousAt,?_,left hx,(h.act_undo _).symm.trans (congrArg h.act (right hx).symm)⟩⟩
  change 0<ρ x
  by_contra! hn
  obtain ⟨y,hy,zero⟩:=conn.intermediate_value hx sv (fun a ha=>(ra a ha).continuousAt.continuousWithinAt) (show (0:ℝ)∈Icc (ρ x) (ρ (F3.source v)) from ⟨hn,p₀.le⟩)
  exact nzr y hy zero
end
end Ericksen.Variable
