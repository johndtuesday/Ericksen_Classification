import Ericksen.NetLeafReciprocalRigidity
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The reciprocal leaf equations eliminate u at a one-sided physical mark.
The constants ρ and ρ+1 need only be nonzero, as holds for any labeling
of a positive simple spectrum. -/
theorem physical_net_one_sided_u_zero {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (pLive : netBends L F.base.coords 0≠0) (qZero : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    netBends L F.base.coords 3=0 := by
  let p:=F.base.coords
  let ρ:=netRatio (fun k=>(d k)⁻¹)
  let u:=fun x=>netBends L x 3
  let w:=fun x=>Real.exp (-2*L 1 x)
  let h:=fun x=>Real.exp (2*L 1 x)
  let a:=fun x=> -2*(ρ+1)/ρ*((u x)*(u x))
  let c:=fun x=> 2*Real.exp (-2*L 0 x)/ρ*((u x)*(u x))
  have eq:=physical_net_reciprocal_leaf_equations pos inj net pLive qZero
  have inv : (fun x=>(w x)⁻¹)=h :=by funext x;simp [w,h,neg_mul,Real.exp_neg]
  dsimp only at eq
  rw [show (fun y=>(Real.exp (-2*L 1 y))⁻¹)=h from inv] at eq
  have units:=net_cyclic_ratios (w:=fun i=>(d i)⁻¹) (fun i=>inv_ne_zero (pos i).ne') (inv_injective.comp inj)
  have rn : ρ≠0:=units.1
  have rp : ρ+1≠0:=units.2.1
  by_contra nz
  have un : u p≠0:=nz
  have an : a p≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) rp) rn) (mul_ne_zero un un)
  have cn : c p≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) rn) (mul_ne_zero un un)
  apply cn
  apply net_leaf_reciprocal_rigidity (w:=w) (h:=h) (a:=a) (c:=c) 1 2 _ _ an
  · filter_upwards [net.2.2.2] with x data
    have su:=net_bends_smooth data.1 3
    exact ⟨(contDiffAt_const.mul (data.1 1)).exp,(contDiffAt_const.mul (data.1 1)).exp,
      (contDiffAt_const.mul (su.mul su)).differentiableAt (by decide),
      (((contDiffAt_const.mul ((contDiffAt_const.mul (data.1 0)).exp)).div_const ρ).mul (su.mul su)).differentiableAt (by decide)⟩
  · filter_upwards [net.2.2.2,eq] with x data ⟨xx,yy,dx,dy,dL,_⟩
    have su:=(net_bends_smooth data.1 3).differentiableAt (by decide) |>.hasFDerivAt
    have sq:=su.mul su
    have da:=sq.const_mul (-2*(ρ+1)/ρ)
    have dc:=((((data.1 0).differentiableAt (by decide)).hasFDerivAt.const_mul (-2:ℝ)).exp.const_mul 2).mul_const ρ⁻¹
    have ca:=dc.mul sq
    have ux : fderiv ℝ u x (basisVector 1)=0:=dx
    have uy : fderiv ℝ u x (basisVector 2)=0:=dy
    change fderiv ℝ (L 0) x (basisVector 1)=0 at dL
    refine ⟨by simp [h,w,←Real.exp_add],?_,?_,?_,?_,?_⟩
    · simpa only [a,pow_two] using xx
    · simpa only [c,pow_two] using yy
    · change fderiv ℝ (fun z=> -2*(ρ+1)/ρ*(u z*u z)) x _=_
      rw [da.fderiv]; simpa [u] using congrArg (fun t : ℝ=>(-2*(ρ+1)/ρ)*(u x*t+u x*t)) ux
    · change fderiv ℝ (fun z=> -2*(ρ+1)/ρ*(u z*u z)) x _=_
      rw [da.fderiv]; simpa [u] using congrArg (fun t : ℝ=>(-2*(ρ+1)/ρ)*(u x*t+u x*t)) uy
    · change fderiv ℝ (fun z=>2*Real.exp (-2*L 0 z)/ρ*(u z*u z)) x _=_
      simp only [div_eq_mul_inv]
      rw [ca.fderiv]
      change _*(u x*fderiv ℝ u x (basisVector 1)+u x*fderiv ℝ u x (basisVector 1))+
        _*((ρ⁻¹)*(2*(Real.exp _*(-2*fderiv ℝ (L 0) x (basisVector 1)))))=0
      rw [ux,dL];ring

/-- The four physical bends q,s,u,v vanish together on a neighborhood
of the one-sided mark. -/
theorem physical_net_one_sided_four_zero {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (pLive : netBends L F.base.coords 0≠0) (qZero : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    ∀ᶠ x in 𝓝 F.base.coords, netBends L x 2=0 ∧ netBends L x 4=0 ∧ netBends L x 3=0 ∧ netBends L x 5=0 := by
  filter_upwards [physical_principal_net_rebase net,qZero.eventually_nhds,
    physical_net_one_sided_rows pos inj net pLive qZero,physical_net_one_sided_umbilical pos inj net pLive qZero]
    with x reb q row ⟨qz,sz,vu,_,_⟩
  obtain ⟨_,_,_,_,actual⟩:=reb
  have uz:=physical_net_one_sided_u_zero pos inj actual row.1 q
  change netBends L x 3=0 at uz
  exact ⟨qz,sz,uz,by simpa [uz] using vu⟩
end
end Ericksen.OneTwist
