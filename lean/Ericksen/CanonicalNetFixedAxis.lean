import Ericksen.CanonicalNetZeroBranch
import Ericksen.NetBendConnection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Four vanishing bend entries force the first physical director to
be constant in the original spatial development on an open germ. -/
theorem physical_net_axis_of_four_zero {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) (four : ∀ᶠ x in 𝓝 F.base.coords,
      netBends L x 2=0 ∧ netBends L x 4=0 ∧ netBends L x 3=0 ∧ netBends L x 5=0) :
    ∀ᶠ y in 𝓝 f.point,principalColumn f.axes 0 y=principalColumn f.axes 0 f.point := by
  let n:=principalColumn f.axes 0
  let N:=n ∘ placed F
  have sf:=F.smooth.contDiffAt (F.openSource.mem_nhds F.hasBase)
  have forward : Tendsto (placed F) (𝓝 F.base.coords) (𝓝 f.point) := net.1 ▸ sf.continuousAt.tendsto
  have constant : ∀ᶠ x in 𝓝 F.base.coords,N x=N F.base.coords := by
    have all : ∀ᶠ x in 𝓝 F.base.coords,DifferentiableAt ℝ N x ∧ fderiv ℝ N x=0 := by
      filter_upwards [four,physical_net_angular_action net,forward.eventually f.frame,F.openSource.mem_nhds F.hasBase]
        with x ⟨q,s,u,v⟩ ang frm xs
      have col (a : Fin 3) : (fun z=>n z a)=(fun z=>f.axes z a 0):=funext (principalColumn_apply f.axes 0 a)
      have reg : ContDiffAt ℝ ∞ n (placed F x) := contDiffAt_pi.mpr fun a=>by rw [col];exact frm.2.2.2 a 0
      have dN : DifferentiableAt ℝ N x := (reg.comp x (F.smooth.contDiffAt (F.openSource.mem_nhds xs))).differentiableAt (by decide)
      refine ⟨dN,?_⟩
      have dn (i a : Fin 3) : netD L i (fun z=>N z a) x=0 := by
        have h:=ang i 0 a
        have kill (k : Fin 3) : crossProduct (basisVector 0) (fun b=>netAngularMatrix (netBends L x) b i) k=0 := by
          fin_cases i <;> fin_cases k <;> simp [cross_apply,basisVector,netAngularMatrix,q,s,u,v]
        simpa only [kill,zero_mul,Finset.sum_const_zero] using h
      have basis (i : Fin 3) : fderiv ℝ N x (basisVector i)=0 := by
        funext a
        have comp : pd i (fun z=>N z a) x=fderiv ℝ N x (basisVector i) a :=
          DFunLike.congr_fun ((hasFDerivAt_pi'.mp dN.hasFDerivAt a).fderiv) _
        rw [←comp,net_pd_from_frame L,dn,mul_zero];rfl
      ext z a
      have hz : fderiv ℝ N x z=0 := by
        conv_lhs=>rw [←basis_sum z,map_sum]
        simp [map_smul,basis]
      exact congrFun hz a
    obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp all
    filter_upwards [Metric.ball_mem_nhds F.base.coords hr] with x hx
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball _ _).isPreconnected
      (fun z hz=>(ball hz).1.differentiableWithinAt) (fun z hz=>(ball hz).2) hx (Metric.mem_ball_self hr)
  have ib : inverseCoord F (placed F F.base.coords)=F.base.coords:=congrArg Material.coords (F.leftInv _ F.hasBase)
  have target:=F.mapsTo _ F.hasBase
  rw [←net.1]
  have back : Tendsto (inverseCoord F) (𝓝 (placed F F.base.coords)) (𝓝 F.base.coords) := by
    have ct : Tendsto (inverseCoord F) (𝓝 (placed F F.base.coords)) (𝓝 (inverseCoord F (placed F F.base.coords))) :=
      (F.smoothInverse.contDiffAt (F.openTarget.mem_nhds target)).continuousAt.tendsto
    rwa [ib] at ct
  filter_upwards [back.eventually constant,F.openTarget.mem_nhds target] with z hz zt
  have right : placed F (inverseCoord F z)=z:=congrArg Current.coords (F.rightInv _ zt)
  simpa only [N,Function.comp_apply,right] using hz

/-- In the canonical p≠0, q=0 branch the original spatial first
principal direction is constant near the original physical point. -/
theorem physical_net_one_sided_fixed_axis {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (pLive : netBends L F.base.coords 0≠0) (qZero : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    ∀ᶠ y in 𝓝 f.point,principalColumn f.axes 0 y=principalColumn f.axes 0 f.point :=
  physical_net_axis_of_four_zero net (physical_net_one_sided_four_zero pos inj net pLive qZero)
end
end Ericksen.OneTwist
