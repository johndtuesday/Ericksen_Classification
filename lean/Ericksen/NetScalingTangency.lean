import Ericksen.NetDefectDimension
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The infinitesimal positive weighted scaling of the actual nine state coordinates. -/
def netEuler (x : Vec 9) (j : Fin 9) : ℝ := netStateWeight j*x j

/-- For a smooth rank-three state chart with the isolated complex defect fibre,
the weighted Euler vector belongs to the spatial derivative image, at every
interior point. The four-parameter map is the actual scaling of that chart. -/
theorem net_euler_in_range {U : Set V} {S : V → Vec 9} (op : IsOpen U)
    (onlyZero : ∀ x ∈ netPatchCone U S, x 3+x 5=0 → x 1+x 4=0 → x 0+x 2=0 → x=0)
    {z : V} (mem : z ∈ U) {A : V →L[ℝ] Vec 9} (hd : HasStrictFDerivAt S A z)
    (rank : Function.Injective A) : netEuler (S z) ∈ LinearMap.range A.toLinearMap := by
  let π₀ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let πₛ : (Fin 4 → ℝ) →L[ℝ] V := ContinuousLinearMap.pi fun i : Fin 3 => ContinuousLinearMap.proj i.succ
  let b : Fin 4 → ℝ := Fin.cons 1 z
  have b₀ : π₀ b=1 := rfl
  have bₛ : πₛ b=z := by funext i; change Fin.cons (α := fun _ => ℝ) 1 z i.succ = z i; rw [Fin.cons_succ]
  let D : (Fin 4 → ℝ) →L[ℝ] Vec 9 := A.comp πₛ + π₀.smulRight (netEuler (S z))
  have deriv : HasStrictFDerivAt (fun v j => (π₀ v)^netStateWeight j * S (πₛ v) j) D b := by
    apply hasStrictFDerivAt_pi''
    intro j
    have t := (hasStrictDerivAt_pow (netStateWeight j) (π₀ b)).comp_hasStrictFDerivAt b π₀.hasStrictFDerivAt
    have hs := hasStrictFDerivAt_pi'.mp hd j
    rw [←bₛ] at hs
    have s := hs.comp b πₛ.hasStrictFDerivAt
    convert t.mul s using 1
    ext v
    simp [D,π₀,netEuler,bₛ,b₀,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    ring
  have patch : ∀ᶠ v in 𝓝 b, πₛ v ∈ U ∧ 0<π₀ v :=
    (πₛ.continuous.continuousAt.tendsto.eventually (op.mem_nhds (bₛ.symm ▸ mem))).and
      (π₀.continuous.continuousAt.tendsto.eventually (lt_mem_nhds (b₀.symm ▸ zero_lt_one)))
  have fail := net_scaled_rank_obstruction onlyZero πₛ π₀ b patch D deriv
  classical
  apply Classical.byContradiction
  intro outside
  apply fail
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective D.toLinearMap)
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have sum : A (πₛ v)+(π₀ v) • netEuler (S z)=0 := hv
  have h₀ : π₀ v=0 := by
    by_contra nz
    apply outside
    refine ⟨(-(π₀ v)⁻¹) • πₛ v,?_⟩
    have eq := eq_neg_of_add_eq_zero_left sum
    simp [eq,smul_smul,nz]
  have tail : πₛ v=0 := rank (by simpa [h₀] using sum)
  funext i; refine Fin.cases h₀ (fun j => ?_) i
  exact congrFun tail j

/-- At every nearby spatial rank-three point of the original physical net,
a unique spatial tangent vector induces the weighted Euler variation. -/
theorem physical_net_euler_tangent {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L) (ord : 0 < netRatio (fun i => (d i)⁻¹)) :
    let ρ := netRatio (fun i => (d i)⁻¹)
    let S := netNineState (normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
      (normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
    ∀ᶠ z in 𝓝 F.base.coords, Function.Injective (fderiv ℝ S z) →
      ∃! w : V, fderiv ℝ S z w = netEuler (S z) := by
  intro ρ S
  obtain ⟨U,op,mem,follow,vertex⟩ := physical_net_defect_vertex pos inj net ord
  have onlyZero (x : Fin 9 → ℂ) (hx : x ∈ netPatchCone U S) (hX : x 3+x 5=0)
      (hY : x 1+x 4=0) (hZ : x 0+x 2=0) : x=0 := by
    have h : x ∈ {x ∈ netPatchCone U S | x 3+x 5=0 ∧ x 1+x 4=0 ∧ x 0+x 2=0} := ⟨hx,hX,hY,hZ⟩
    rwa [vertex,Set.mem_singleton_iff] at h
  filter_upwards [op.mem_nhds mem,net.2.2.2] with z hz data
  intro rank
  have reg : ContDiffAt ℝ ∞ S z :=
    contDiffAt_pi.mpr (net_nine_smooth data.1 (Real.sqrt ρ) (Real.sqrt (ρ+1)))
  obtain ⟨w,hw⟩ := net_euler_in_range op onlyZero hz (reg.hasStrictFDerivAt (by simp)) rank
  exact ⟨w,hw,fun v hv => rank (hv.trans hw.symm)⟩
end
end Ericksen.OneTwist
