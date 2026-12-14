import Ericksen.NetEulerEvolutionBracket
import Ericksen.NetMetricFromBrackets
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The normalized nine physical measurements as one map in the parameter
chart. Indices zero through five are the bends, and the last three are the auxiliary readings. -/
def physicalNetState (d : V) (L : Fin 3 → V → ℝ) : V → Vec 9 :=
  let ρ:=netRatio (fun i=>(d i)⁻¹)
  netNineState (normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
    (normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)))

/-- If the derivative of the actual state is injective at the mark,
the weighted Euler direction lifts to a smooth common rate-one homothety.
The physical defect-fibre theorem supplies the tangency on neighboring states. -/
theorem physical_rank_three_homothety {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) (rank : Function.Injective (fderiv ℝ (physicalNetState d L) F.base.coords)) :
    ∃ X : V → V,ContDiffAt ℝ ∞ X F.base.coords ∧ ∀ᶠ y in 𝓝 F.base.coords,
      fderiv ℝ (physicalNetState d L) y (X y)=netEuler (physicalNetState d L y) ∧
      netCommonRate L (fun i=>(d i)⁻¹) X 1 y := by
  let S:=physicalNetState d L
  let ρ:=netRatio (fun i=>(d i)⁻¹)
  let e:=normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
  have reg {y : V} (hy : ∀ i,ContDiffAt ℝ ∞ (L i) y) : ContDiffAt ℝ ∞ S y :=
    contDiffAt_pi.mpr (net_nine_smooth hy _ _)
  obtain ⟨X,sx,lift⟩:=net_state_tangent_lift (S:=S) (H:=netEuler) (reg net.2.2.2.self_of_nhds.1)
    (net_euler_jet (S F.base.coords)).2.contDiffAt rank ((physical_net_euler_tangent pos inj net ord).mono fun y h hi=>(h hi).exists)
  have xr : ContDiffAt ℝ 1 X F.base.coords:=sx.of_le (by decide)
  refine ⟨X,sx,?_⟩
  filter_upwards [lift.eventually_nhds,(physical_net_evolution_related pos inj net ord).eventually_nhds,
    net.2.2.2,xr.eventually (by decide)] with y hl hr hy dx
  have here:=hl.self_of_nhds
  refine ⟨here.2,net_common_of_normalized_brackets (A:=Real.sqrt ρ) (C:=Real.sqrt (ρ+1))
    (Real.sqrt_pos.mpr ord).ne' (Real.sqrt_pos.mpr (by dsimp only [ρ];linarith)).ne'
    (fun i=>(hy.1 i).differentiableAt (by decide)) (dx.differentiableAt (by decide)) (fun i=>?_) _⟩
  have de : ContDiffAt ℝ ∞ (e i) y:=contDiffAt_const.smul ((hy.1 i).neg.exp.smul contDiffAt_const)
  have bracketJet:=bracket_of_related_fields S X (e i) netEuler (netEvolutionVector i) y ((reg hy.1).of_le (by decide))
    (dx.differentiableAt (by decide)) (de.differentiableAt (by decide)) (net_euler_jet (S y)).1.differentiableAt
    ((net_evolution_vector_smooth i).differentiable (by decide) _) (hl.mono fun _ h=>h.2) (hr.mono fun _ h=>h i)
  rw [net_euler_evolution_bracket] at bracketJet
  rw [one_smul]
  apply here.1
  exact bracketJet.symm.trans (hr.self_of_nhds i).symm

/-- At a fully coupled physical mark the state derivative has a nontrivial
kernel. A full-rank mark would supply a forbidden proper homothety. -/
theorem physical_fully_coupled_state_singular {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    ¬Function.Injective (fderiv ℝ (physicalNetState d L) F.base.coords) := by
  intro rank
  have ord:=net_ratio_positive_of_order (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  obtain ⟨X,_,law⟩:=physical_rank_three_homothety pos inj net ord rank
  exact physical_active_similarity_exclusion pos inj lo hi net (law.mono fun _ h=>h.2) coupled (by norm_num)

/-- The dimension of the image of the derivative of the nine physical
measurements is at most two throughout a neighborhood of a fully coupled
mark, without an assumption that rank is constant. -/
theorem physical_fully_coupled_state_rank_le_two {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    ∀ᶠ y in 𝓝 F.base.coords,Module.finrank ℝ (LinearMap.range (fderiv ℝ (physicalNetState d L) y).toLinearMap)≤2 := by
  filter_upwards [physical_principal_net_rebase net,physical_full_coupling_near net coupled] with y reb bends
  obtain ⟨hF,hJ,g,_,localNet⟩:=reb
  let D:=(fderiv ℝ (physicalNetState d L) y).toLinearMap
  have dead : ¬Function.Injective D:=physical_fully_coupled_state_singular pos inj lo hi localNet bends
  have nz : LinearMap.ker D≠⊥:=fun zero=>dead (LinearMap.ker_eq_bot.mp zero)
  have positive:=Submodule.one_le_finrank_iff.mpr nz
  have total:=D.finrank_range_add_finrank_ker
  have dim : Module.finrank ℝ V=3:=by simp [V]
  change Module.finrank ℝ (LinearMap.range D)≤2
  omega
end
end Ericksen.OneTwist
