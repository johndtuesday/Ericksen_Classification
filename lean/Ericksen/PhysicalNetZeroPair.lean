import Ericksen.CanonicalNetFixedAxis
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Plane.Dilation Ericksen.Compatibility
noncomputable section

/-- When the opposite bends p and q both vanish on a germ, the third
direction in their two equations forces uv=rs=0 throughout that germ. -/
theorem physical_net_zero_pair_products {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (pv : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 0=0) (qv : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    ∀ᶠ x in 𝓝 F.base.coords, netBends L x 3*netBends L x 5=0 ∧ netBends L x 1*netBends L x 4=0 := by
  let ρ:=netRatio (fun k=>(d k)⁻¹)
  have units:=net_cyclic_ratios (w:=fun i=>(d i)⁻¹) (fun i=>inv_ne_zero (pos i).ne') (inv_injective.comp inj)
  have rn : ρ≠0:=units.1
  have rp : ρ+1≠0:=units.2.1
  filter_upwards [pv.eventually_nhds,qv.eventually_nhds,physical_net_first_order pos inj net] with x p q tab
  let b:=netBends L x
  have dz (k) (z : ∀ᶠ y in 𝓝 x,netBends L y k=0) : netD L 2 (fun y=>netBends L y k) x=0 := by
    have h : (fun y=>netBends L y k)=ᶠ[𝓝 x] fun _=>0:=z
    simp [netD,along,h.fderiv_eq]
  have P : netD L 2 (fun y=>netBends L y 0) x= -(b 0)^2-b 3*b 5/ρ :=tab 2 0
  have Q : netD L 2 (fun y=>netBends L y 2) x=(b 2)^2-b 1*b 4/(ρ+1) :=tab 2 2
  rw [dz _ p,show b 0=0 from p.self_of_nhds] at P
  rw [dz _ q,show b 2=0 from q.self_of_nhds] at Q
  constructor
  · apply (div_eq_zero_iff.mp (show b 3*b 5/ρ=0 by linarith only [P])).resolve_right rn
  · apply (div_eq_zero_iff.mp (show b 1*b 4/(ρ+1)=0 by linarith only [Q])).resolve_right rp

/-- The product branch has a fixed vanishing member in each remaining
opposite pair, even if several bends vanish at the original point. -/
theorem physical_net_zero_pair_germs {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) (pv : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 0=0)
    (qv : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    let Z:=fun k=>∀ᶠ x in 𝓝 F.base.coords,netBends L x k=0
    (Z 3 ∨ Z 5) ∧ (Z 1 ∨ Z 4) := by
  have b:=net_bends_analytic_of_lengths (physical_net_chart_analytic pos inj net ord).self_of_nhds.1
  have prod:=physical_net_zero_pair_products pos inj net pv qv
  exact ⟨pole_analytic_zero_factor (b 3) (b 5) (prod.mono fun _ h=>h.1),
    pole_analytic_zero_factor (b 1) (b 4) (prod.mono fun _ h=>h.2)⟩

/-- Analytic continuation through zeros of p: if q vanishes on a germ
and p is nonzero arbitrarily close, the first director is fixed near
the original point, even when p vanishes there. -/
theorem physical_net_one_sided_fixed_axis_at_limit {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) (pv : ∃ᶠ x in 𝓝 F.base.coords,netBends L x 0≠0)
    (qv : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) :
    ∀ᶠ y in 𝓝 f.point,principalColumn f.axes 0 y=principalColumn f.axes 0 f.point := by
  have b:=net_bends_analytic_of_lengths (physical_net_chart_analytic pos inj net ord).self_of_nhds.1
  have branch : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 0≠0 →
      netBends L x 2=0 ∧ netBends L x 4=0 ∧ netBends L x 3=0 ∧ netBends L x 5=0 := by
    filter_upwards [physical_principal_net_rebase net,qv.eventually_nhds] with x reb q
    obtain ⟨_,_,_,_,g⟩:=reb
    intro px;exact (physical_net_one_sided_four_zero pos inj g px q).self_of_nhds
  have nz : ¬∀ᶠ x in 𝓝 F.base.coords,netBends L x 0=0 :=by
    intro hz; obtain ⟨x,h,z⟩:=(pv.and_eventually hz).exists; exact h z
  have choose (k : Fin 6) (h : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 0≠0 → netBends L x k=0) :
      ∀ᶠ x in 𝓝 F.base.coords,netBends L x k=0 := by
    apply (pole_analytic_zero_factor (b 0) (b k) _).resolve_left nz
    filter_upwards [h] with x hx
    by_cases z : netBends L x 0=0
    · exact mul_eq_zero_of_left z _
    · exact mul_eq_zero_of_right _ (hx z)
  exact physical_net_axis_of_four_zero net (qv.and ((choose 4 (branch.mono fun _ h l=>(h l).2.1)).and
    ((choose 3 (branch.mono fun _ h l=>(h l).2.2.1)).and (choose 5 (branch.mono fun _ h l=>(h l).2.2.2)))))
end
end Ericksen.OneTwist
