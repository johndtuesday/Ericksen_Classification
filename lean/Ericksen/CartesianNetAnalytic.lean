import Ericksen.AnalyticPoleDevelopments
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- The actual spatial principal frame, all nine state components in spatial
coordinates, and the inverse placement are analytic on the image of the
normalized chart. The equality with the original frame holds on a neighborhood. -/
theorem physical_cartesian_net_analytic {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3→V→ℝ}
    (pos : ∀ k,0<d k) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let S:=netNineState (normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
      (normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
    ∀ᶠ y in 𝓝 F.base.coords,(∀ a i,AnalyticAt ℝ (fun x=>f.axes x a i) (placed F y)) ∧
      AnalyticAt ℝ (S ∘ inverseCoord F) (placed F y) ∧ AnalyticAt ℝ (inverseCoord f.chart) (placed F y) := by
  intro ρ S
  filter_upwards [physical_net_developments_analytic pos inj net ord,physical_net_chart_analytic pos inj net ord,
    F.openSource.mem_nhds F.hasBase,eventually_eventually_nhds.mpr net.2.2.2] with y dev reg mem eq
  have back : inverseCoord F (placed F y)=y := congrArg Material.coords (F.leftInv y mem)
  have near : ∀ᶠ x in 𝓝 (placed F y),placed F (inverseCoord F x)=x := by
    filter_upwards [F.openTarget.mem_nhds (F.mapsTo _ mem)] with x hx
    exact congrArg Current.coords (F.rightInv x hx)
  have revert {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V→E}
      (ag : AnalyticAt ℝ (g ∘ placed F) y) : AnalyticAt ℝ g (placed F y) := by
    rw [←back] at ag
    exact (ag.comp dev.2.2.1).congr (near.mono fun x h=>congrArg g h)
  have ast : AnalyticAt ℝ S (inverseCoord F (placed F y)) := by rw [back]; exact reg.2
  refine ⟨?_,ast.comp dev.2.2.1,?_⟩
  · intro a i
    apply revert (g:=fun x=>f.axes x a i)
    have col : AnalyticAt ℝ (pd i (placed F)) y := ((ContinuousLinearMap.apply ℝ V (basisVector i)).analyticAt _).comp dev.1.fderiv
    have component := (analyticAt_pi_iff.mp col a).div (reg.1 i).rexp' (Real.exp_ne_zero _)
    apply component.congr
    filter_upwards [eq] with x hx
    change pd i (placed F) x a/Real.exp (L i x)=f.axes (placed F x) a i
    rw [hx.2.2.1 i,Pi.smul_apply,smul_eq_mul,principalColumn_apply]
    field_simp
  · apply revert (g:=inverseCoord f.chart)
    rw [←net.2.2.1]
    exact dev.2.1

/-- Start on the original physical germ. Vanishing of all three twists near
the mark produces the normalized coordinates, with an analytic spatial
principal frame and inverse placement at the original marked point. Every
simple pole with a live incoming bend has an analytic local development. -/
theorem physical_zero_twist_analytic_net {d : V} (f : BasedFrame d) (pos : ∀ k,0<d k)
    (inj : Function.Injective d) (ord : 0<netRatio (fun i=>(d i)⁻¹))
    (zero : ∀ᶠ x in 𝓝 f.point,∀ k,principalTwist f.axes k x=0) :
    (∀ a i,AnalyticAt ℝ (fun x=>f.axes x a i) f.point) ∧ AnalyticAt ℝ (inverseCoord f.chart) f.point ∧
    ∃ F J L,physicalPrincipalNet f F J L ∧
      ∀ᶠ z in 𝓝 F.base.coords,∀ n i j : Fin 3,i≠j → n≠i → n≠j → ∀ b : ℝ,b≠0 →
        netD L i (L n) z≠0 → netAnalyticPoleCoordinates L (fun m=> -b*d n+b*d m) n i j z := by
  obtain ⟨F,J,L,net⟩:=physical_normalized_net f pos inj zero
  have spatial := (physical_cartesian_net_analytic pos inj net ord).self_of_nhds
  rw [net.1] at spatial
  exact ⟨spatial.1,spatial.2.2,F,J,L,net,physical_analytic_pole_charts pos inj net ord⟩
end
end Ericksen.OneTwist
