import Ericksen.PhysicalNullCurvature
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Convert an arbitrary developed-coordinate neighborhood at positive
lapse to a uniform spatial rectangle and a common open time neighborhood. -/
theorem null_positive_box {p : V} (pos : 0<p 1) {P : V → Prop} (near : ∀ᶠ y in 𝓝 p,P y) :
    ∃ (T : Set ℝ) (a b u v : ℝ),T∈𝓝 (p 0) ∧ 0≤a ∧ p 1∈Ioo a b ∧ p 2∈Ioo u v ∧
      ∀ t∈T,∀ x∈Ioo a b,∀ z∈Ioo u v,P ![t,x,z] := by
  have idp : nullCoordinates (p 0,p 1,p 2)=p := by funext i;fin_cases i <;> rfl
  have lim := ((null_coordinate_identifications (p 0,p 1,p 2) p).1.continuousAt.tendsto)
  rw [idp] at lim
  obtain ⟨T,mt,S,ms,h⟩:=mem_nhds_prod_iff.mp (lim.eventually near)
  obtain ⟨X,mx,Z,mz,sp⟩:=mem_nhds_prod_iff.mp ms
  obtain ⟨a,b,xm,ix⟩:=mem_nhds_iff_exists_Ioo_subset.mp mx
  obtain ⟨u,v,zm,iz⟩:=mem_nhds_iff_exists_Ioo_subset.mp mz
  refine ⟨T,max 0 a,b,u,v,mt,le_max_left _ _,⟨max_lt pos xm.1,xm.2⟩,zm,?_⟩
  intro t ht x hx z hz
  exact h (a:=(t,x,z)) ⟨ht,sp (a:=(x,z)) ⟨ix ⟨(le_max_right 0 a).trans_lt hx.1,hx.2⟩,iz hz⟩⟩

/-- The time, lapse, and height partials read by differentiating the three
one-variable coordinate lines, including the time derivative at fixed (x,z). -/
theorem null_triple_slice_jets {f : V → ℝ} {t x z : ℝ} (a : AnalyticAt ℝ f ![t,x,z]) :
    HasDerivAt (fun s=>f ![s,x,z]) (pd 0 f ![t,x,z]) t ∧
    HasDerivAt (fun s=>f ![t,s,z]) (pd 1 f ![t,x,z]) x ∧
    HasDerivAt (fun s=>f ![t,x,s]) (pd 2 f ![t,x,z]) z := by
  refine ⟨?_,null_coordinate_slices a.differentiableAt⟩
  apply a.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun s=>(![s,x,z] : V)) t
  apply hasDerivAt_pi.mpr;intro i;fin_cases i <;> first
    | simpa [basisVector] using hasDerivAt_id' t
    | simpa [basisVector] using hasDerivAt_const t x
    | simpa [basisVector] using hasDerivAt_const t z

/-- Both spatial coordinate lines in the developed chart are continuous. -/
theorem null_spatial_lines (t x z : ℝ) :
    ContinuousAt (fun s : ℝ=>(![t,s,z] : V)) x ∧ ContinuousAt (fun s : ℝ=>(![t,x,s] : V)) z := by
  constructor <;> apply continuousAt_pi.mpr <;> intro i <;> fin_cases i <;> first | exact continuousAt_const | exact continuousAt_id

/-- At a fixed time, nested one-variable derivatives on either spatial
axis equal the corresponding pure Cartesian Hessian readings. -/
theorem null_slice_hessians {w : V → ℝ} {t x z : ℝ} (a : AnalyticAt ℝ w ![t,x,z]) :
    let W:=fun x z : ℝ=>w ![t,x,z]
    nullDx (nullDx W) x z=pd 1 (pd 1 w) ![t,x,z] ∧
      nullDz (nullDz W) x z=pd 2 (pd 2 w) ![t,x,z] := by
  intro W
  have cx : ContinuousAt (fun s : ℝ=>(![t,s,z] : V)) x := (null_spatial_lines t x z).1
  have cz : ContinuousAt (fun s : ℝ=>(![t,x,s] : V)) z := (null_spatial_lines t x z).2
  have dx : (fun s=>nullDx W s z) =ᶠ[𝓝 x] fun s=>pd 1 w ![t,s,z] :=
    (cx.tendsto.eventually a.eventually_analyticAt).mono fun s h=>(null_triple_slice_jets h).2.1.deriv
  have dz : (fun s=>nullDz W x s) =ᶠ[𝓝 z] fun s=>pd 2 w ![t,x,s] :=
    (cz.tendsto.eventually a.eventually_analyticAt).mono fun s h=>(null_triple_slice_jets h).2.2.deriv
  exact ⟨dx.deriv_eq.trans (null_triple_slice_jets (null_partial_analytic a 1)).2.1.deriv,
    dz.deriv_eq.trans (null_triple_slice_jets (null_partial_analytic a 2)).2.2.deriv⟩

/-- The vertical derivative of the frozen-time curvature source in the
rectangular obstruction is precisely the developed partial of chi. -/
theorem null_slice_source {w : V → ℝ} {k : ℝ → ℝ} {t x z : ℝ}
    (a : AnalyticAt ℝ w ![t,x,z]) (ak : AnalyticAt ℝ k t) :
    let W:=fun x z : ℝ=>w ![t,x,z];let wt:=fun x z : ℝ=>deriv (fun s=>w ![s,x,z]) t
    nullDz (nullTimeSource W wt (k t)) x z=pd 2 (nullDevelopedSource w k) ![t,x,z] := by
  intro W wt
  have cz : ContinuousAt (fun s : ℝ=>(![t,x,s] : V)) z := (null_spatial_lines t x z).2
  have eq : (fun s=>nullTimeSource W wt (k t) x s) =ᶠ[𝓝 z] fun s=>nullDevelopedSource w k ![t,x,s] := by
    filter_upwards [cz.tendsto.eventually a.eventually_analyticAt] with s h
    obtain ⟨time,hx,hz⟩:=null_triple_slice_jets h
    dsimp only [nullTimeSource,W,wt,nullDx,nullDz,nullDevelopedSource]
    rw [time.deriv,hx.deriv,hz.deriv];rfl
  exact eq.deriv_eq.trans (null_triple_slice_jets (null_developed_source_jet a ak).1).2.2.deriv

/-- Jointly analytic two-variable profiles supply all time-space
regularity required of the separated profiles in the rectangular theorem. -/
theorem null_profile_slice_regularity {A : ℝ × ℝ → ℝ} {t s : ℝ} (a : AnalyticAt ℝ A (t,s)) :
    AnalyticAt ℝ (fun z=>A (t,z)) s ∧ AnalyticAt ℝ (deriv fun z=>A (t,z)) s ∧
      AnalyticAt ℝ (fun z=>deriv (fun u=>A (u,z)) t) s ∧ DifferentiableAt ℝ (fun u=>A (u,s)) t := by
  have line : AnalyticAt ℝ (fun z : ℝ=>(t,z)) s := analyticAt_const.prod analyticAt_id
  have h:=a.comp line
  have rate (z : ℝ) (g : AnalyticAt ℝ A (t,z)) :
      deriv (fun u=>A (u,z)) t=fderiv ℝ A (t,z) (1,0) := by
    exact (g.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).deriv
  have ar:=((ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).analyticAt _).comp a.fderiv
  have eq := (line.continuousAt.tendsto.eventually a.eventually_analyticAt).mono rate
  exact ⟨h,h.deriv,(ar.comp line).congr (eq.mono fun _ h=>h.symm),(a.comp (f:=fun u : ℝ=>(u,s)) (analyticAt_id.prod analyticAt_const)).differentiableAt⟩

end
end Ericksen.OneTwist
