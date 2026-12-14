import Ericksen.NetBracketIdeal
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Cubic, differential closure, and the three actual cyclic bracket laws,
as polynomial identities of a single complex net ideal. -/
def netIdealLaws (I : Ideal (MvPolynomial (Fin 9) ℂ)) : Prop :=
  netConeCubic X ∈ I ∧ (∀ i p, p ∈ I → netLie i p ∈ I) ∧
    ∀ k, netBracketResidual 0 1 4 5 k ∈ I ∧ netBracketResidual 1 2 0 1 k ∈ I ∧
      netBracketResidual 2 0 3 2 k ∈ I

/-- An open neighborhood of the specified physical mark supplies the cubic,
all three cyclic coordinate residuals, and differential stability on its
positively scaled complex closure. -/
theorem physical_net_ideal_laws {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0 < netRatio (fun i => (d i)⁻¹)) :
    let ρ := netRatio (fun i => (d i)⁻¹)
    let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let S := netNineState e B
    ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧
      netIdealLaws (vanishingIdeal (netPatchCone U S)) := by
  intro ρ e B S
  have near : ∀ᶠ y in 𝓝 F.base.coords,
      (∀ i k, along (e i) (fun t => S t k) y = readout S (netEvolutionFields i k) y) ∧
      netConeCubic (S y)=0 ∧ ∀ j, ContDiffAt ℝ ∞ (L j) y := by
    filter_upwards [physical_net_transport pos inj net ord,physical_normalized_cubic pos inj net ord,net.2.2.2] with y h c hy
    exact ⟨h,c.1,hy.1⟩
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp near
  have h : follows U S e netEvolutionFields := fun _ hy => (sub hy).1
  have reg (y) (hy : y ∈ U) (k) : ContDiffAt ℝ ∞ (fun t => S t k) y :=
    net_nine_smooth (sub hy).2.2 _ _ k
  have de (y) (hy : y ∈ U) (i) : DifferentiableAt ℝ (e i) y := by
    have sm : ContDiffAt ℝ ∞ (e i) y := contDiffAt_const.smul (((sub hy).2.2 i).neg.exp.smul contDiffAt_const)
    exact sm.differentiableAt (by decide)
  refine ⟨U,op,mem,h,net_cubic_mem_patch_ideal (fun y hy => (sub hy).2.1),
    fun i p hp => net_patch_ideal_invariant op (fun y hy k => (reg y hy k).differentiableAt (by decide)) h i hp,?_⟩
  intro k
  have get := net_bracket_mem_ideal op h (fun y hy k => (reg y hy k).of_le (by decide)) de
  have br (y) (hy : y ∈ U) := normalized_net_brackets (sub hy).2.2 (Real.sqrt ρ) (Real.sqrt (ρ+1))
  exact ⟨get 0 1 4 5 rfl rfl (fun y hy => (br y hy).1) k,
    get 1 2 0 1 rfl rfl (fun y hy => (br y hy).2.1) k,
    get 2 0 3 2 rfl rfl (fun y hy => (br y hy).2.2) k⟩

/-- Every cone point satisfies the equations in an ideal with the net laws
and all finite ordered derivatives of each of those equations. -/
theorem net_ideal_word {I : Ideal (MvPolynomial (Fin 9) ℂ)} (law : netIdealLaws I)
    (w : List (Fin 3)) {p} (hp : p ∈ I) : netFieldWord w p ∈ I := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact law.2.1 i _ ih
end
end Ericksen.OneTwist
