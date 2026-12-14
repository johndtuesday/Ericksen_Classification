import Ericksen.NullMixedDerivative
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Logarithmic coordinate form of a principal Codazzi component. The
physical frame derivative and both metric connection terms are retained
until the horizontal weights cancel. -/
theorem null_principal_codazzi_component {L : Fin 3 → V → ℝ} {t y : V} {i j : Fin 3}
    (ij : i≠j) (ni : i≠1) (nj : j≠1) (nz : ∀ k,k≠1 → t k≠0)
    (co : netLeafCodazziRate L t 1 i j j y=netLeafCodazziRate L t 1 j i j y) :
    pd i (netShapeRate L 1 j) y=pd i (L j) y*(netShapeRate L 1 i y-netShapeRate L 1 j y) := by
  simp [netLeafCodazziRate,net_leaf_gamma_eq nz,ni,nj,netLeg,netSlope,ij,ij.symm,net_log_offdiag] at co
  rw [net_pd_from_frame L i (netShapeRate L 1 j),net_pd_from_frame L i (L j),co];ring

/-- On the physical simple middle pole the two transverse shape rates
satisfy the ordinary principal-label Codazzi equations on a common germ. -/
theorem physical_middle_codazzi_rates {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) :
    let S := netShapeRate L 1
    ∀ᶠ y in 𝓝 F.base.coords,pd 2 (S 0) y=pd 2 (L 0) y*(S 2 y-S 0 y) ∧
      pd 0 (S 2) y=pd 0 (L 2) y*(S 0 y-S 2 y) := by
  intro S
  let t := fun m=> -(1:ℝ)*d 1+1*d m
  have nz (i) (hi : i≠1) : t i≠0 := by
    change -1*d 1+1*d i≠0;rw [show -1*d 1+1*d i=d i-d 1 by ring];exact sub_ne_zero.mpr (inj.ne hi)
  filter_upwards [physical_net_pole_zero pos inj net] with y h
  have c (i j : Fin 3) (ij : i≠j) (ni : i≠1) (nj : j≠1) :=
    null_principal_codazzi_component ij ni nj nz ((h 1 i j ij ni.symm nj.symm 1 one_ne_zero).2.1 j nj)
  exact ⟨c 2 0 (by decide) (by decide) (by decide),c 0 2 (by decide) (by decide) (by decide)⟩

/-- The shape eigenvalue is analytic wherever all principal log lengths are. -/
theorem null_shape_rate_analytic {L : Fin 3 → V → ℝ} {p : V} (reg : ∀ i,AnalyticAt ℝ (L i) p) (k : Fin 3) :
    AnalyticAt ℝ (netShapeRate L 1 k) p := by
  unfold netShapeRate;rw [funext (netD_eq L 1 (L k))]
  exact (reg 1).neg.rexp'.mul (null_partial_analytic (reg k) 1)

/-- Each of the two shape-weighted forward coordinate differentials has
an analytic primitive on the physical leaves, with analytic dependence on
the middle parameter. Closedness follows from the two principal Codazzi
rows and the mixed derivative of the developing coordinate. -/
theorem physical_null_shape_primitive {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {Z : V → ℝ} {t : V} {K : PartialHomeomorph V V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (reg : ∀ i,AnalyticAt ℝ (L i) F.base.coords) (chart : isMovingMiddlePoleChart L t F.base.coords Z K)
    {q : V → ℝ} (which : q∈[netLapse L 1,Z]) :
    ∃ P : V → ℝ,AnalyticAt ℝ P F.base.coords ∧
      pd 0 P =ᶠ[𝓝 F.base.coords] (fun y=>netShapeRate L 1 0 y*pd 0 q y) ∧
      pd 2 P =ᶠ[𝓝 F.base.coords] (fun y=>netShapeRate L 1 2 y*pd 2 q y) := by
  obtain ⟨al,az,_⟩:=moving_chart_readings chart
  have aq : AnalyticAt ℝ q F.base.coords := by
    rcases List.mem_cons.mp which with e|e
    · exact e.symm ▸ al
    · simpa [List.mem_singleton.mp e] using az
  have ar (i) := null_shape_rate_analytic reg i
  apply middle_pole_pair_primitive ((ar 0).mul (null_partial_analytic aq 0)) ((ar 2).mul (null_partial_analytic aq 2))
  filter_upwards [physical_middle_codazzi_rates pos inj net,null_mixed_developing_jets chart reg,
    aq.eventually_analyticAt,(ar 0).eventually_analyticAt,(ar 2).eventually_analyticAt] with y c m a b e
  change pd 2 (fun u=>netShapeRate L 1 0 u*pd 0 q u) y=pd 0 (fun u=>netShapeRate L 1 2 u*pd 2 q u) y
  rw [(null_partial_rules b.differentiableAt (null_partial_analytic a 0).differentiableAt 2).2.2,
    (null_partial_rules e.differentiableAt (null_partial_analytic a 2).differentiableAt 0).2.2,
    pd_commute a.contDiffAt 0 2,c.1,c.2,m q which];ring

end
end Ericksen.OneTwist
