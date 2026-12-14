import Ericksen.NetOneSidedRows
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- On the branch p≠0 and q=0, applying [D₃,D₁] to v−u forces
u+v=0 throughout a neighborhood. Both tangential derivatives of u vanish there. -/
theorem physical_net_one_sided_umbilical {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (pLive : netBends L F.base.coords 0≠0) (qZero : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    let b:=fun (k : Fin 6) x=>netBends L x k
    ∀ᶠ x in 𝓝 F.base.coords,b 2 x=0 ∧ b 4 x=0 ∧ b 5 x= -b 3 x ∧
      netD L 1 (b 3) x=0 ∧ netD L 2 (b 3) x=0 := by
  intro b
  let e:=netFrameField L
  let Y:=fun x=>b 5 x-b 3 x
  let H:=fun x=>(b 3 x)^2+(b 5 x)^2
  have rows:=physical_net_one_sided_rows pos inj net pLive qZero
  have grd:=physical_net_one_sided_gradient pos inj net pLive qZero
  filter_upwards [rows,grd.eventually_nhds,net.2.2.2,physical_net_first_order pos inj net]
    with x ⟨pn,qx,sx,_,_⟩ g data tab
  have sm (k) : ContDiffAt ℝ ∞ (b k) x:=net_bends_smooth data.1 k
  have se (i) : DifferentiableAt ℝ (e i) x:=((data.1 i).neg.exp.smul contDiffAt_const).differentiableAt (by decide)
  have hc:=commutes_on_scalar (e 2) (e 0) Y x (((sm 5).sub (sm 3)).of_le (by decide)) (se 2) (se 0)
  have one : netD L 0 Y =ᶠ[𝓝 x] H :=g.mono fun _ h=>h.1
  have three : netD L 2 Y =ᶠ[𝓝 x] fun _=>0 :=g.mono fun _ h=>h.2.2.1
  have qt : netD L 2 (L 0) x=0 := neg_eq_zero.mp qx
  have br:=net_frame_bracket data.1 2 0
  rw [qt,zero_smul,sub_zero] at br
  change fderiv ℝ (netD L 0 Y) x (e 2 x) - fderiv ℝ (netD L 2 Y) x (e 0 x) = _ at hc
  change bracket (e 2) (e 0) x = netD L 0 (L 2) x • e 2 x at br
  simp only [one.fderiv_eq,three.fderiv_eq,fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,sub_zero,br,map_smul] at hc
  have dY : fderiv ℝ Y x (e 2 x)=0:=three.self_of_nhds
  rw [dY,smul_zero] at hc
  have h3:=(sm 3).differentiableAt (by decide) |>.hasFDerivAt
  have h5:=(sm 5).differentiableAt (by decide) |>.hasFDerivAt
  have dH := (h3.mul h3).add (h5.mul h5)
  change fderiv ℝ (fun x=>(b 3 x)^2+(b 5 x)^2) x (e 2 x)=0 at hc
  simp only [pow_two] at hc
  rw [dH.fderiv] at hc
  have gu : fderiv ℝ (b 3) x (e 2 x)= -b 0 x*(b 3 x+b 5 x) :=g.self_of_nhds.2.2.2.1
  have gv : fderiv ℝ (b 5) x (e 2 x)= -b 0 x*(b 3 x+b 5 x) :=g.self_of_nhds.2.2.2.2
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,gu,gv] at hc
  have prod : b 0 x*(b 3 x+b 5 x)^2=0 := by linear_combination -hc/2
  have X:=sq_eq_zero_iff.mp ((mul_eq_zero.mp prod).resolve_left pn)
  have u1 : netD L 1 (b 3) x=b 1 x*(b 3 x+b 5 x):=tab 1 3
  refine ⟨qx,sx,by linarith only [X],by simpa [X] using u1,?_⟩
  simpa [X] using gu
end
end Ericksen.OneTwist
