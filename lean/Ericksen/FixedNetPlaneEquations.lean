import Ericksen.PhysicalNetFixedDirection
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- In the four-zero labeling the axis log length has zero gradient, and every
log length has zero axial derivative in the normalized principal coordinates. -/
theorem fixed_net_axial_rates {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) (four : netFourZero L F.base.coords) :
    ∀ᶠ x in 𝓝 F.base.coords,∀ i,pd i (L 0) x=0 ∧ pd 0 (L i) x=0 := by
  filter_upwards [four,net.2.2.2.eventually_nhds] with x ⟨q,s,u,v⟩ loc i
  have h:=net_log_gradient loc.self_of_nhds.1 (loc.mono fun _ st=>st.2.1)
  rw [net_pd_from_frame L i,net_pd_from_frame L 0,h,h]
  fin_cases i <;> simp [q,s,u,v]

/-- The axis log length and the product of the two transverse Lamé factors are
constant on a full open germ through the marked point. -/
theorem fixed_net_axial_length {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) (four : netFourZero L F.base.coords) :
    ∀ᶠ x in 𝓝 F.base.coords,L 0 x=L 0 F.base.coords ∧
      Real.exp (L 1 x)*Real.exp (L 2 x)=Real.exp (-L 0 F.base.coords) := by
  have patch := (fixed_net_axial_rates net four).and net.2.2.2
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp patch
  have grad {x} (hx : x∈Metric.ball F.base.coords r) : fderiv ℝ (L 0) x=0 := by
    ext z
    conv_lhs=>rw [←basis_sum z,map_sum]
    simp only [map_smul]
    have h (i : Fin 3) : fderiv ℝ (L 0) x (basisVector i)=0:=((ball hx).1 i).1
    simp [h]
  filter_upwards [Metric.ball_mem_nhds F.base.coords hr] with x hx
  have value:=Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball _ _).isPreconnected
    (fun z hz=>((ball hz).2.1 0).differentiableAt (by decide) |>.differentiableWithinAt)
    (fun z hz=>grad hz) hx (Metric.mem_ball_self hr)
  refine ⟨value,?_⟩
  have vol:= (ball hx).2.2.1
  rw [Fin.sum_univ_three,value] at vol
  rw [←Real.exp_add];congr 1;linarith

/-- The two scalar planar flatness equations hold on the full marked germ,
including points where either remaining transverse bend vanishes. -/
theorem fixed_net_plane_equations {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (four : netFourZero L F.base.coords) :
    let w:=fun x=>Real.exp (-2*L 1 x)
    ∀ᶠ x in 𝓝 F.base.coords,pd 1 (pd 1 w) x=0 ∧ pd 2 (pd 2 (fun z=>(w z)⁻¹)) x=0 := by
  intro w
  let ρ:=netRatio (fun k=>(d k)⁻¹)
  let b:=fun (k : Fin 6) x=>netBends L x k
  filter_upwards [four.eventually_nhds,net.2.2.2.eventually_nhds,physical_net_first_order pos inj net]
    with x branch germ tab
  have reg:=germ.self_of_nhds.1
  obtain ⟨q,s,u,v⟩:=branch.self_of_nhds
  have fy : netD L 1 (L 1) =ᶠ[𝓝 x] b 1 := by
    filter_upwards [germ.eventually_nhds,branch] with z loc br
    have h:=net_log_gradient loc.self_of_nhds.1 (loc.mono fun _ st=>st.2.1) 1 1
    change _=netBends L z 1-netBends L z 4 at h
    simpa [br.2.1,b] using h
  have gz : netD L 2 (L 2) x= -b 0 x := by
    have h:=net_log_gradient reg (germ.mono fun _ st=>st.2.1) 2 2
    change _=netBends L x 2-netBends L x 0 at h
    simpa [q,b] using h
  have r1 : netD L 1 (b 1) x=(b 1 x)^2-(ρ+1)*(b 3 x)*(b 5 x)/ρ:=tab 1 1
  have p2 : netD L 2 (b 0) x= -(b 0 x)^2-(b 3 x)*(b 5 x)/ρ:=tab 2 0
  have bz : b 3 x=0:=u
  simp only [bz,mul_zero,zero_mul,zero_div,sub_zero] at r1 p2
  have ll:=germ.mono fun _ st=>st.1 1
  constructor
  · rw [net_leaf_exp_second (L:=L) (-2) 1 ll (reg 1),fy.self_of_nhds,
      show netD L 1 (netD L 1 (L 1)) x=netD L 1 (b 1) x from
        DFunLike.congr_fun (fy.fderiv_eq (𝕜:=ℝ)) _,r1];ring
  · rw [show (fun y=>(w y)⁻¹)=(fun y=>Real.exp (2*L 1 y)) by funext y;simp [w,neg_mul,Real.exp_neg],
      net_leaf_exp_second (L:=L) 2 2 ll (reg 2),gz,show netD L 2 (L 1)=b 0 from rfl,p2];ring
end
end Ericksen.OneTwist
