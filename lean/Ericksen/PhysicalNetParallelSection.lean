import Ericksen.NetKernelPropagation
import Ericksen.NetLogStateColumns
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Every specified state-kernel velocity extends to a smooth parallel
section of the physical net. The section is diagonal affine in the normalized
coordinates and remains in the kernel even when the state rank changes. -/
theorem physical_prescribed_net_parallel {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) (v : V) (ker : fderiv ℝ (physicalNetState d L) F.base.coords v=0) :
    let p:=F.base.coords
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let ℓ : V :=fun i=>fderiv ℝ (L i) p v
    let Y:=netAffineTrial p v ℓ
    Y p=v ∧ ∀ᶠ x in 𝓝 p, fderiv ℝ (physicalNetState d L) x (Y x)=0 ∧
      ∀ i, fderiv ℝ (L i) x (Y x)=ℓ i ∧ bracket (normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)) i) Y x=0 := by
  intro p ρ ℓ Y
  let T:=netLogState d L
  let S:=physicalNetState d L
  let B:=netLogColumn (Real.sqrt ρ) (Real.sqrt (ρ+1))
  have eq:=physical_net_log_columns pos inj net ord
  have split {x : V} (reg : ∀ i,ContDiffAt ℝ ∞ (L i) x) (u : V) :
      fderiv ℝ T x u=(fderiv ℝ S x u,fun i=>fderiv ℝ (L i) x u) := by
    have ds : ContDiffAt ℝ ∞ S x := contDiffAt_pi.mpr (net_nine_smooth reg _ _)
    have dl : HasFDerivAt (fun z i=>L i z) (ContinuousLinearMap.pi fun i=>fderiv ℝ (L i) x) x := hasFDerivAt_pi'.mpr (fun i=>(reg i).differentiableAt (by decide) |>.hasFDerivAt)
    exact DFunLike.congr_fun (((ds.differentiableAt (by decide)).hasFDerivAt.prodMk dl).fderiv) u
  have initial:=split net.2.2.2.self_of_nhds.1 v
  have prop := net_kernel_trial_propagates (T:=T) B (eq.mono fun _ h=>h.1)
    (net_log_column_smooth _ _) (eq.mono fun _ h=>h.2) v ((congrArg Prod.fst initial).trans ker)
  have length : (fderiv ℝ T p v).2=ℓ := congrArg Prod.snd initial
  rw [length] at prop
  refine ⟨net_affine_trial_base p v ℓ,?_⟩
  filter_upwards [prop,net.2.2.2] with x vanish actual
  have data := (split actual.1 (Y x)).symm.trans vanish
  refine ⟨congrArg Prod.fst data,fun i=>?_⟩
  have rate : fderiv ℝ (L i) x (Y x)=ℓ i :=congrFun (congrArg Prod.snd data) i
  refine ⟨rate,?_⟩
  rw [net_affine_trial_bracket (fun j=>(actual.1 j).differentiableAt (by decide)),rate,sub_self,zero_smul]

/-- A single singular derivative suffices for a nonzero commuting germ.
There is no neighborhood rank requirement in this implication. -/
theorem physical_net_commuting_of_singular {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) (sing : ¬Function.Injective (fderiv ℝ (physicalNetState d L) F.base.coords)) :
    netCommutingGerm d L F.base.coords := by
  let D:=(fderiv ℝ (physicalNetState d L) F.base.coords).toLinearMap
  have nz : LinearMap.ker D≠⊥ :=fun h=>sing (LinearMap.ker_eq_bot.mp h)
  obtain ⟨v,ker,live⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨atBase,near⟩:=physical_prescribed_net_parallel pos inj net ord v ker
  refine ⟨_,atBase.symm ▸ live,?_⟩
  filter_upwards [near] with x h
  exact ⟨(net_affine_trial_jet _ _ _ _).differentiableAt,fun i=>(h.2 i).2⟩

/-- The constant-rank statement from §F.3.12 follows already from the
inequality at the base point. -/
theorem physical_net_commuting_of_rank_lt_three {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹))
    (rank : Module.finrank ℝ (LinearMap.range (fderiv ℝ (physicalNetState d L) F.base.coords).toLinearMap)<3) :
    netCommutingGerm d L F.base.coords := by
  apply physical_net_commuting_of_singular pos inj net ord
  intro injD
  have dim:=LinearMap.finrank_range_of_inj (f:=(fderiv ℝ (physicalNetState d L) F.base.coords).toLinearMap) injD
  simp [V] at dim
  omega

/-- The rank-three homothety and the singular-state Killing field
together exclude every fully coupled mark of an ordered physical net. -/
theorem physical_net_not_fully_coupled {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) :
    ¬∀ i j, i≠j → netD L i (L j) F.base.coords≠0 := by
  intro coupled
  have ord:=net_ratio_positive_of_order (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  exact physical_no_commuting_germ pos inj lo hi net coupled
    (physical_net_commuting_of_singular pos inj net ord (physical_fully_coupled_state_singular pos inj lo hi net coupled))
end
end Ericksen.OneTwist
