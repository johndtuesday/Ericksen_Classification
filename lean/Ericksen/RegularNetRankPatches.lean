import Ericksen.FullyCoupledStateRank
import Ericksen.StateRankNeighborhood
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Two entries of (F.1) cannot both vanish when the first bend is
nonzero. The common product of u and v cancels, leaving p²+r². -/
theorem net_bend_nonstationary (b : Vec 6) (z : V) (nz : b 0≠0) :
    netNormalizedTable b z 0 2≠0 ∨ netNormalizedTable b z 1 1≠0 := by
  by_contra! both
  obtain ⟨a,c⟩:=both
  change -(b 0)^2-b 3*b 5=0 at a
  change (b 1)^2-b 3*b 5=0 at c
  nlinarith [sq_pos_of_ne_zero nz,sq_nonneg (b 1)]

/-- On the fully coupled germ, the physical state rank lies in {1,2}
throughout a neighborhood, including points where the rank can change. -/
theorem physical_state_rank_one_or_two {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    let S:=physicalNetState d L
    ∀ᶠ y in 𝓝 F.base.coords,let r:=Module.finrank ℝ (LinearMap.range (fderiv ℝ S y).toLinearMap)
      r=1 ∨ r=2 := by
  intro S
  let ρ:=netRatio (fun i=>(d i)⁻¹)
  have ord : 0<ρ:=net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  let A:=Real.sqrt ρ
  let C:=Real.sqrt (ρ+1)
  let B:=normalizedNetBends L A C
  let e:=normalizedNetField L A C
  filter_upwards [physical_fully_coupled_state_rank_le_two pos inj lo hi net coupled,physical_net_evolution_related pos inj net ord,
    normalized_bends_live_near (A:=A) (C:=C) (Real.sqrt_pos.mpr ord).ne' (Real.sqrt_pos.mpr (by linarith : 0<ρ+1)).ne' net coupled] with y bound law nz
  let D:=(fderiv ℝ S y).toLinearMap
  let b:=fun k=>B k y
  let Z:=netAuxiliary e B y
  have read (i : Fin 3) (k : Fin 6) : D (e i y) (Fin.castAdd 3 k)=netNormalizedTable b Z k i := by
    have h:=congrFun (law i) (Fin.castAdd 3 k)
    have val:=congrFun (net_evolution_readout b Z i) (Fin.castAdd 3 k)
    simp only [Fin.append_left,net_bend_rule_real] at val
    exact h.trans val
  have nonzero : LinearMap.range D≠⊥ := by
    intro zero
    have van (i k) : netNormalizedTable b Z k i=0 := by
      have h : D (e i y)∈LinearMap.range D:=⟨_,rfl⟩
      rw [zero,Submodule.mem_bot] at h
      exact (read i k).symm.trans (congrFun h _)
    rcases net_bend_nonstationary b Z (nz 0) with h|h
    exact h (van 2 0)
    exact h (van 1 1)
  have positive:=Submodule.one_le_finrank_iff.mpr nonzero
  change Module.finrank ℝ (LinearMap.range D)≤2 at bound
  change Module.finrank ℝ (LinearMap.range D)=1 ∨ Module.finrank ℝ (LinearMap.range D)=2
  omega

/-- Every neighborhood of the mark contains an open patch of constant
physical state rank one or two. The rank at the initial mark need not
be locally constant. -/
theorem physical_constant_lower_rank_frequent {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    let S:=physicalNetState d L
    ∃ᶠ p in 𝓝 F.base.coords,∃ k : ℕ,(k=1 ∨ k=2) ∧
      ∀ᶠ y in 𝓝 p,Module.finrank ℝ (LinearMap.range (fderiv ℝ S y).toLinearMap)=k := by
  intro S
  let r:=fun y=>Module.finrank ℝ (LinearMap.range (fderiv ℝ S y).toLinearMap)
  have dich:=physical_state_rank_one_or_two pos inj lo hi net coupled
  by_cases two : ∃ᶠ p in 𝓝 F.base.coords,r p=2
  · apply (two.and_eventually (dich.eventually_nhds.and net.2.2.2)).mono
    rintro p ⟨hp,near,reg,_⟩
    have sm : ContDiffAt ℝ ∞ S p:=contDiffAt_pi.mpr (net_nine_smooth reg _ _)
    refine ⟨2,Or.inr rfl,?_⟩
    filter_upwards [state_rank_lower_near S p sm hp,near] with y lb hy
    rcases hy with h|h
    change r y=1 at h
    change 2≤r y at lb
    exact False.elim (by omega)
    exact h
  · have avoid : ∀ᶠ y in 𝓝 F.base.coords,r y≠2:=not_frequently.mp two
    have one : ∀ᶠ y in 𝓝 F.base.coords,r y=1:=(dich.and avoid).mono fun _ h=>h.1.resolve_right h.2
    exact (one.eventually_nhds.mono fun _ h=>⟨1,Or.inl rfl,h⟩).frequently
end
end Ericksen.OneTwist
