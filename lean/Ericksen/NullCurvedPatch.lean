import Ericksen.NullCurvatureSlices
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Restrict the two Cartesian curvature identities to the exact six
one-variable derivative witnesses of the rectangular obstruction. -/
theorem null_curvature_rectangle {w U : V → ℝ} {k : ℝ → ℝ} {a b u v t : ℝ}
    (ak : AnalyticAt ℝ k t) (reg : ∀ x∈Ioo a b,∀ z∈Ioo u v,let y : V:=![t,x,z]
      AnalyticAt ℝ w y ∧ AnalyticAt ℝ U y ∧ ∀ i : Fin 3,i≠0 →
        pd i (pd 2 (nullDevelopedSource w k)) y+pd 2 w y*pd i (pd 2 w) y=pd i U y/2) :
    let W:=fun x z : ℝ=>w ![t,x,z];let wt:=fun x z : ℝ=>deriv (fun s=>w ![s,x,z]) t
    nullCurvatureRows a b u v (fun x z=>U ![t,x,z]) (nullDz (nullTimeSource W wt (k t))) (nullDz W) := by
  intro W wt x hx z hz
  let y : V:=![t,x,z];let C:=pd 2 (nullDevelopedSource w k);let S:=pd 2 w
  obtain ⟨aw,au,row⟩:=reg x hx z hz
  have c:= (null_triple_slice_jets (null_partial_analytic (null_developed_source_jet aw ak).1 2)).2
  have s:= (null_triple_slice_jets (null_partial_analytic aw 2)).2
  have Uj:=(null_triple_slice_jets au).2
  have xc : (fun r=>nullDz (nullTimeSource W wt (k t)) r z) =ᶠ[𝓝 x] fun r=>C ![t,r,z] := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr;exact null_slice_source (reg r hr z hz).1 ak
  have zc : (fun r=>nullDz (nullTimeSource W wt (k t)) x r) =ᶠ[𝓝 z] fun r=>C ![t,x,r] := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with r hr;exact null_slice_source (reg x hx r hr).1 ak
  have xs : (fun r=>nullDz W r z) =ᶠ[𝓝 x] fun r=>S ![t,r,z] := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr;exact (null_triple_slice_jets (reg r hr z hz).1).2.2.deriv
  have zs : (fun r=>nullDz W x r) =ᶠ[𝓝 z] fun r=>S ![t,x,r] := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with r hr;exact (null_triple_slice_jets (reg x hx r hr).1).2.2.deriv
  have value : nullDz W x z=S y := xs.self_of_nhds
  refine ⟨pd 1 C y,pd 1 S y,pd 2 C y,pd 2 S y,c.1.congr_of_eventuallyEq xc,s.1.congr_of_eventuallyEq xs,?_,
    c.2.congr_of_eventuallyEq zc,s.2.congr_of_eventuallyEq zs,?_⟩
  · apply Uj.1.congr_deriv;rw [value];exact (eq_div_iff (by norm_num : (2:ℝ)≠0)).mp (row 1 (by decide)) |>.symm.trans (mul_comm _ _)
  · apply Uj.2.congr_deriv;rw [value];exact (eq_div_iff (by norm_num : (2:ℝ)≠0)).mp (row 2 (by decide)) |>.symm.trans (mul_comm _ _)

/-- An analytic germ satisfying (N2), (N3), and the two (N4) rows cannot
have nonzero second vertical derivative of its separated profile at the mark. -/
theorem null_curved_profile_excluded {w U : V → ℝ} {k : ℝ → ℝ} {P Q : ℝ × ℝ → ℝ} {p : V} {ν : ℝ}
    (pos : 0<p 1) (gap : ν≠0) (aw : AnalyticAt ℝ w p) (au : AnalyticAt ℝ U p)
    (ak : AnalyticAt ℝ k (p 0)) (ap : AnalyticAt ℝ P (p 0,p 2)) (aq : AnalyticAt ℝ Q (p 0,p 1))
    (eq : ∀ᶠ y in 𝓝 p,w y=k (y 0)*y 2/y 1+P (y 0,y 2)/Real.sqrt (y 1)+Q (y 0,y 1) ∧
      (U y)^2*pd 1 (pd 1 w) y=ν*pd 2 (pd 2 w) y ∧ ∀ i : Fin 3,i≠0 →
        pd i (pd 2 (nullDevelopedSource w k)) y+pd 2 w y*pd i (pd 2 w) y=pd i U y/2) :
    deriv (deriv (fun z=>P (p 0,z))) (p 2)=0 := by
  by_contra bad
  have vert:= (null_profile_slice_regularity ap).2.1.deriv.continuousAt.eventually_ne bad
  have pp : ContinuousAt (fun y : V=>(y 0,y 2)) p := (continuousAt_apply 0 p).prodMk (continuousAt_apply 2 p)
  have qq : ContinuousAt (fun y : V=>(y 0,y 1)) p := (continuousAt_apply 0 p).prodMk (continuousAt_apply 1 p)
  have all:=eq.and (aw.eventually_analyticAt.and (au.eventually_analyticAt.and
    ((pp.tendsto.eventually ap.eventually_analyticAt).and ((qq.tendsto.eventually aq.eventually_analyticAt).and
    ((continuousAt_apply 2 p).tendsto.eventually vert)))))
  obtain ⟨T,a,b,u,v,mt,pa,hx,hz,box⟩:=null_positive_box pos all
  let τ:=p 0
  have mark : τ∈T := mem_of_mem_nhds mt
  let W:=fun t x z : ℝ=>w ![t,x,z];let A:=fun t z=>P (t,z);let G:=fun t x=>Q (t,x)
  have S (x) (mx : x∈Ioo a b) (z) (mz : z∈Ioo u v) := box τ mark x mx z mz
  have Freg (z) (mz : z∈Ioo u v) := null_profile_slice_regularity (S (p 1) hx z mz).2.2.2.1
  have Greg (x) (mx : x∈Ioo a b) := null_profile_slice_regularity (S x mx (p 2) hz).2.2.2.2.1
  apply null_developing_potential_impossible (τ:=τ) pa (hx.1.trans hx.2) (hz.1.trans hz.2) gap W k A G (fun x z=>U ![τ,x,z])
  · intro x mx z mz;filter_upwards [mt] with t ht;exact (box t ht x mx z mz).1.1
  · exact ak.differentiableAt
  · intro z mz;exact (Freg z mz).2.2.2
  · intro x mx;exact (Greg x mx).2.2.2
  · intro z mz;have e:=Freg z mz;exact ⟨e.1.differentiableAt,e.2.1.differentiableAt,e.2.2.1.differentiableAt⟩
  · intro x mx;have e:=Greg x mx;exact ⟨e.1.differentiableAt,e.2.1.differentiableAt⟩
  · intro x mx;exact (Greg x mx).2.1.deriv.continuousAt.continuousWithinAt
  · intro x mx z mz;exact ((S x mx z mz).2.2.1.continuousAt.comp (f:=fun s : ℝ=>(![τ,x,s] : V)) (null_spatial_lines τ x z).2).continuousWithinAt
  · intro z mz;exact (S (p 1) hx z mz).2.2.2.2.2
  · intro x mx z mz;obtain ⟨xx,zz⟩:=null_slice_hessians (S x mx z mz).2.1
    change (U _ )^2*nullDx (nullDx (fun x z=>w ![τ,x,z])) x z=ν*nullDz (nullDz (fun x z=>w ![τ,x,z])) x z
    rw [xx,zz];exact (S x mx z mz).1.2.1
  · apply null_curvature_rectangle ak
    intro x mx z mz;exact ⟨(S x mx z mz).2.1,(S x mx z mz).2.2.1,(S x mx z mz).1.2.2⟩

end
end Ericksen.OneTwist
