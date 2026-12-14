import Ericksen.NetPersistentZeroBend
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- On the canonical one-sided branch, the q equation forces s to vanish
on the germ and fixes the two free derivatives of u and v. The table
here is the unscaled physical table for the actual labeling. -/
theorem physical_net_one_sided_rows {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (pLive : netBends L F.base.coords 0≠0) (qZero : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    let b:=fun (k : Fin 6) x=>netBends L x k
    ∀ᶠ x in 𝓝 F.base.coords, b 0 x≠0 ∧ b 2 x=0 ∧ b 4 x=0 ∧
      netD L 2 (b 3) x= -b 0 x*(b 3 x+b 5 x) ∧ netD L 1 (b 5) x=b 1 x*(b 3 x+b 5 x) := by
  intro b
  have pNear:=(net_bends_smooth net.2.2.2.self_of_nhds.1 0).continuousAt.eventually_ne pLive
  have tab:=physical_net_first_order pos inj net
  have zeroRow (k : Fin 6) (x : V) (h : ∀ᶠ y in 𝓝 x,b k y=0) (i : Fin 3) : netD L i (b k) x=0 := by
    have eq : b k =ᶠ[𝓝 x] fun _=>0:=h
    simp [netD,along,eq.fderiv_eq]
  have sNear : ∀ᶠ x in 𝓝 F.base.coords,b 4 x=0 := by
    filter_upwards [pNear,tab,qZero.eventually_nhds] with x pn t q
    have h:=t 1 2
    change netD L 1 (b 2) x= -b 4 x*(b 0 x+b 2 x) at h
    rw [zeroRow _ _ q,show b 2 x=0 from q.self_of_nhds,add_zero] at h
    exact neg_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right pn)
  filter_upwards [pNear,qZero.eventually_nhds,sNear.eventually_nhds,tab] with x pn q s t
  have qx : b 2 x=0:=q.self_of_nhds
  have sx : b 4 x=0:=s.self_of_nhds
  refine ⟨pn,qx,sx,?_,?_⟩
  · have h:=t 0 2
    change netD L 0 (b 2) x = netD L 2 (b 3) x + b 0 x*(b 3 x+b 5 x)-2*b 2 x*b 3 x+b 2 x*b 5 x at h
    rw [zeroRow _ _ q,qx] at h
    linarith
  · have h:=t 0 4
    change netD L 0 (b 4) x = netD L 1 (b 5) x-b 1 x*(b 3 x+b 5 x)-b 3 x*b 4 x+2*b 4 x*b 5 x at h
    rw [zeroRow _ _ s,sx] at h
    linarith

/-- The unscaled table on the open one-sided branch fixes the full
gradient of Y₁=v−u and the normal derivatives of u and v. -/
theorem physical_net_one_sided_gradient {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (pLive : netBends L F.base.coords 0≠0) (qZero : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    let b:=fun (k : Fin 6) x=>netBends L x k
    let Y:=fun x=>b 5 x-b 3 x
    ∀ᶠ x in 𝓝 F.base.coords,netD L 0 Y x=(b 3 x)^2+(b 5 x)^2 ∧
      netD L 1 Y x=0 ∧ netD L 2 Y x=0 ∧
      netD L 2 (b 3) x= -b 0 x*(b 3 x+b 5 x) ∧ netD L 2 (b 5) x= -b 0 x*(b 3 x+b 5 x) := by
  intro b Y
  filter_upwards [physical_net_one_sided_rows pos inj net pLive qZero,physical_net_first_order pos inj net,net.2.2.2]
    with x ⟨_,qx,sx,du,dv⟩ t h
  let ρ:=netRatio (fun k=>(d k)⁻¹)
  have der (i) : netD L i Y x=netD L i (b 5) x-netD L i (b 3) x := by
    unfold netD along Y
    rw [fderiv_sub ((net_bends_smooth h.1 5).differentiableAt (by decide)) ((net_bends_smooth h.1 3).differentiableAt (by decide))]
    rfl
  have u0 : netD L 0 (b 3) x= -(b 3 x)^2+ρ*b 1 x*b 4 x/(ρ+1):=t 0 3
  have v0 : netD L 0 (b 5) x=(b 5 x)^2+ρ*b 0 x*b 2 x:=t 0 5
  have u1 : netD L 1 (b 3) x=b 1 x*(b 3 x+b 5 x):=t 1 3
  have v2 : netD L 2 (b 5) x= -b 0 x*(b 3 x+b 5 x):=t 2 5
  rw [der,der,der,u0,v0,u1,dv,du,v2]
  simp [b,qx,sx,add_comm]
end
end Ericksen.OneTwist
