import Ericksen.NetAuxiliaryRates
import Ericksen.NetEvolutionGrading
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame
  Ericksen.Phase Ericksen.Plane Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The measured auxiliary slots are smooth wherever the six bends and the frame are smooth. -/
theorem net_auxiliary_smooth {e : Fin 3 → V → V} {B : Fin 6 → V → ℝ} {y : V}
    (se : ∀ i, ContDiffAt ℝ ∞ (e i) y) (sb : ∀ k, ContDiffAt ℝ ∞ (B k) y) (l : Fin 3) :
    ContDiffAt ℝ ∞ (fun t => netAuxiliary e B t l) y := by
  have h (i : Fin 3) (k : Fin 6) : ContDiffAt ℝ ∞ (along (e i) (B k)) y :=
    ((sb k).fderiv_right (m:=∞) (by simp)).clm_apply (se i)
  fin_cases l
  exact h 1 5
  exact h 2 1
  exact h 2 3

/-- All nine physical coordinates are smooth on the normalized principal chart. -/
theorem net_nine_smooth {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ i, ContDiffAt ℝ ∞ (L i) y)
    (A C : ℝ) (k : Fin 9) :
    ContDiffAt ℝ ∞ (fun t => netNineState (normalizedNetField L A C) (normalizedNetBends L A C) t k) y := by
  have se (i : Fin 3) : ContDiffAt ℝ ∞ (normalizedNetField L A C i) y :=
    contDiffAt_const.smul ((reg i).neg.exp.smul contDiffAt_const)
  have sb (j : Fin 6) : ContDiffAt ℝ ∞ (normalizedNetBends L A C j) y := (net_bends_smooth reg j).div_const _
  induction k using @Fin.addCases 6 3 with
  | left j => simpa only [netNineState,Fin.append_left] using sb j
  | right j => simpa only [netNineState,Fin.append_right] using net_auxiliary_smooth se sb j

/-- All 27 coordinate equations on one neighborhood of the physical base point.
The same three explicit polynomial fields work for every positive ordered gap ratio. -/
theorem physical_net_transport {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0 < netRatio (fun i => (d i)⁻¹)) :
    let ρ := netRatio (fun i => (d i)⁻¹)
    let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let S := netNineState e B
    ∀ᶠ y in 𝓝 F.base.coords, ∀ i k, along (e i) (fun t => S t k) y =
      eval (S y) (netEvolutionFields i k) := by
  intro ρ e B S
  have tab := physical_normalized_evolution pos inj net ord
  filter_upwards [eventually_eventually_nhds.mpr tab,net.2.2.2] with y loc hy
  have se (i : Fin 3) : ContDiffAt ℝ ∞ (e i) y := contDiffAt_const.smul ((hy.1 i).neg.exp.smul contDiffAt_const)
  have sb (j : Fin 6) : ContDiffAt ℝ ∞ (B j) y := (net_bends_smooth hy.1 j).div_const _
  let Z := fun l t => netAuxiliary e B t l
  obtain ⟨br01,br12,br20⟩ := normalized_net_brackets hy.1 (Real.sqrt ρ) (Real.sqrt (ρ+1))
  have aux := net_auxiliary_rates (Z:=Z) (fun i => (se i).differentiableAt (by decide))
    (fun k => (sb k).of_le (by decide)) (fun l => (net_auxiliary_smooth se sb l).differentiableAt (by decide))
    loc br01 br12 br20
  intro i k
  have read := congrFun (net_evolution_readout (fun j => B j y) (netAuxiliary e B y) i) k
  change _ = eval (Fin.append (fun k => B k y) (netAuxiliary e B y)) (netEvolutionFields i k)
  rw [read]
  induction k using @Fin.addCases 6 3 with
  | left j => simpa only [S,netNineState,Fin.append_left,net_bend_rule_real] using loc.self_of_nhds i j
  | right j => simpa only [S,netNineState,Fin.append_right] using aux j i

/-- The original triple-zero germ supplies an open coordinate patch on which the
nine smooth readings follow the polynomial fields and satisfy the cubic (F.2). -/
theorem physical_net_transport_patch {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (ord : 0 < netRatio (fun i => (d i)⁻¹))
    (zero : ∀ᶠ y in 𝓝 f.point, ∀ i, principalTwist f.axes i y = 0) :
    ∃ F J L, physicalPrincipalNet f F J L ∧
      let ρ := netRatio (fun i => (d i)⁻¹)
      let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
      let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))
      let S := netNineState e B
      ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧
        ∀ y ∈ U, (∀ k, ContDiffAt ℝ ∞ (fun t => S t k) y) ∧
          netCubic (fun k => B k y) (netAuxiliary e B y) = 0 := by
  obtain ⟨F,J,L,net⟩ := physical_normalized_net f pos inj zero
  refine ⟨F,J,L,net,?_⟩
  let ρ := netRatio (fun i => (d i)⁻¹)
  let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
  let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))
  let S := netNineState e B
  have near : ∀ᶠ y in 𝓝 F.base.coords, (∀ i k, along (e i) (fun t => S t k) y = readout S (netEvolutionFields i k) y) ∧
      (∀ k, ContDiffAt ℝ ∞ (fun t => S t k) y) ∧ netCubic (fun k => B k y) (netAuxiliary e B y) = 0 := by
    filter_upwards [physical_net_transport pos inj net ord,physical_normalized_cubic pos inj net ord,net.2.2.2] with y h c r
    exact ⟨h,net_nine_smooth r.1 _ _,c.1⟩
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp near
  exact ⟨U,op,mem,fun y hy => (sub hy).1,fun y hy => (sub hy).2⟩
end
end Ericksen.OneTwist
