import Ericksen.SmoothNetKernelSections
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
noncomputable section

/-- A local field nonzero at the marked point, differentiable nearby,
and commuting there with all three actual normalized principal directions. -/
def netCommutingGerm (d : V) (L : Fin 3 → V → ℝ) (p : V) : Prop :=
  let ρ:=netRatio (fun i=>(d i)⁻¹)
  let e:=normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
  ∃ Y : V → V,Y p≠0 ∧ ∀ᶠ z in 𝓝 p,DifferentiableAt ℝ Y z ∧ ∀ i,bracket (e i) Y z=0

/-- Any such nonzero parallel section would give a forbidden physical
Killing field, for every signed pattern of bends and components. -/
theorem physical_no_commuting_germ {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    ¬netCommutingGerm d L F.base.coords := by
  let ρ:=netRatio (fun i=>(d i)⁻¹)
  have ord : 0<ρ:=net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  rintro ⟨Y,live,near⟩
  apply physical_active_similarity_exclusion (γ:=0) pos inj lo hi net (X:=Y) _ coupled (fun _=>live)
  filter_upwards [near,net.2.2.2] with y data reg
  apply net_common_of_normalized_brackets (A:=Real.sqrt ρ) (C:=Real.sqrt (ρ+1)) (Real.sqrt_pos.mpr ord).ne'
    (Real.sqrt_pos.mpr (by linarith : 0<ρ+1)).ne' (fun i=>(reg.1 i).differentiableAt (by decide)) data.1
  intro i
  have eq:=data.2 i
  unfold bracket at eq ⊢
  rw [zero_smul]
  exact sub_eq_zero.mpr (sub_eq_zero.mp eq).symm

/-- For the full-coupling contradiction it suffices to construct a
commuting field at regular rank-one and rank-two points. No assertion
at rank changes, and no independent nonvanishing assumption on a
preselected generator, is required. -/
theorem physical_full_coupling_of_regular_section_impossible {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0)
    (sectionAt : ∀ᶠ p in 𝓝 F.base.coords,∀ k : ℕ,(k=1 ∨ k=2) →
      (∀ᶠ y in 𝓝 p,Module.finrank ℝ (LinearMap.range (fderiv ℝ (physicalNetState d L) y).toLinearMap)=k) →
      netCommutingGerm d L p) : False := by
  have regular:=physical_constant_lower_rank_frequent pos inj lo hi net coupled
  obtain ⟨p,⟨k,small,rk⟩,reb,bends,solution⟩:=(regular.and_eventually ((physical_principal_net_rebase net).and
    ((physical_full_coupling_near net coupled).and sectionAt))).exists
  obtain ⟨hF,hJ,g,_,localNet⟩:=reb
  exact physical_no_commuting_germ pos inj lo hi localNet bends (solution k small rk)
end
end Ericksen.OneTwist
