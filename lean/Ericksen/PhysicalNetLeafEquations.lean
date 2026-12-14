import Ericksen.NetLeafExponentialJets
import Ericksen.NetOneSidedUmbilicity
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- On the one-sided branch both reciprocal leaf equations of p. 107 hold
in the original normalized chart, and u and L₁ are constant to first
order in both tangential directions. -/
theorem physical_net_reciprocal_leaf_equations {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (pLive : netBends L F.base.coords 0≠0) (qZero : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    let ρ:=netRatio (fun k=>(d k)⁻¹)
    let u:=fun x=>netBends L x 3
    let w:=fun x=>Real.exp (-2*L 1 x)
    ∀ᶠ x in 𝓝 F.base.coords,
      pd 1 (pd 1 w) x= -2*(ρ+1)/ρ*(u x)^2 ∧
      pd 2 (pd 2 (fun y=>(w y)⁻¹)) x=2*Real.exp (-2*L 0 x)/ρ*(u x)^2 ∧
      pd 1 u x=0 ∧ pd 2 u x=0 ∧ pd 1 (L 0) x=0 ∧ pd 2 (L 0) x=0 := by
  intro ρ u w
  let b:=fun (k : Fin 6) x=>netBends L x k
  have patch:=physical_net_one_sided_umbilical pos inj net pLive qZero
  filter_upwards [patch.eventually_nhds,net.2.2.2.eventually_nhds,physical_net_first_order pos inj net]
    with x branch germ tab
  have reg:=germ.self_of_nhds.1
  obtain ⟨q0,s0,vu,du₁,du₂⟩:=branch.self_of_nhds
  have diag {z} (hz : (∀ i,ContDiffAt ℝ ∞ (L i) z) ∧ ∀ᶠ t in 𝓝 z,∑ j,L j t=0)
      (i j : Fin 3) : netD L i (L j) z=netLogRows (netBends L z) i j:=net_log_gradient hz.1 hz.2 i j
  have fy : netD L 1 (L 1) =ᶠ[𝓝 x] b 1 := by
    filter_upwards [germ.eventually_nhds,branch] with z loc br
    have h:=diag ⟨loc.self_of_nhds.1,loc.mono fun _ st=>st.2.1⟩ 1 1
    change _=netBends L z 1-netBends L z 4 at h
    simpa [br.2.1,b] using h
  have fz : netD L 2 (L 1) = b 0 := rfl
  have gz : netD L 2 (L 2) x= -b 0 x := by
    have h:=diag ⟨reg,germ.mono fun _ st=>st.2.1⟩ 2 2
    change _=netBends L x 2-netBends L x 0 at h
    simpa [q0,b] using h
  have vol : L 0 x+L 1 x+L 2 x=0 :=by simpa only [Fin.sum_univ_three] using germ.self_of_nhds.2.1
  have r1 : netD L 1 (b 1) x=(b 1 x)^2-(ρ+1)*u x*(b 5 x)/ρ:=tab 1 1
  have p2 : netD L 2 (b 0) x= -(b 0 x)^2-u x*(b 5 x)/ρ:=tab 2 0
  have vu' : b 5 x= -u x:=vu
  have ll :=germ.mono fun _ st=>st.1 1
  have inv : (fun y=>(w y)⁻¹)=(fun y=>Real.exp (2*L 1 y)) :=by
    funext y; simp [w,neg_mul,Real.exp_neg]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [net_leaf_exp_second (L:=L) (-2) 1 ll (reg 1),fy.self_of_nhds,
      show netD L 1 (netD L 1 (L 1)) x=netD L 1 (b 1) x from
        DFunLike.congr_fun (fy.fderiv_eq (𝕜:=ℝ)) _,r1,vu']
    rw [show 2*L 1 x+ -2*L 1 x=0 by ring,Real.exp_zero];ring
  · rw [inv,net_leaf_exp_second (L:=L) 2 2 ll (reg 2),gz,fz,p2,vu']
    rw [show 2*L 2 x+2*L 1 x= -2*L 0 x by linarith only [vol]];ring
  · rw [net_pd_from_frame L];simp [show netD L 1 u x=0 from du₁]
  · rw [net_pd_from_frame L];simp [show netD L 2 u x=0 from du₂]
  · rw [net_pd_from_frame L];simp [show netD L 1 (L 0) x=0 from s0]
  · rw [net_pd_from_frame L];simp [show netD L 2 (L 0) x=0 from neg_eq_zero.mp q0]
end
end Ericksen.OneTwist
