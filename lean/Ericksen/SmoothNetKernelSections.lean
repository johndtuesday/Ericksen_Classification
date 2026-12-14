import Ericksen.NetStateKernelConnection
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- At constant state rank, every prescribed kernel vector extends to
a smooth local kernel section. A fixed projection inverts a k-by-k
minor near the mark. No flatness or parallel-transport premise is used. -/
theorem net_constant_rank_kernel_section {S : V → Vec 9} {p v : V} {k : ℕ}
    (reg : ContDiffAt ℝ ∞ S p)
    (rank : ∀ᶠ y in 𝓝 p,Module.finrank ℝ (LinearMap.range (fderiv ℝ S y).toLinearMap)=k)
    (ker : fderiv ℝ S p v=0) :
    ∃ Y : V → V,ContDiffAt ℝ ∞ Y p ∧ Y p=v ∧ ∀ᶠ y in 𝓝 p,fderiv ℝ S y (Y y)=0 := by
  let D:=fderiv ℝ S
  obtain ⟨A,L,undo⟩:=state_rank_splitting (D p) rank.self_of_nhds
  let B:=fun y=>L.comp ((D y).comp A)
  have atp : B p=1:=ContinuousLinearMap.ext undo
  have sd : ContDiffAt ℝ ∞ D p:=reg.fderiv_right (m:=∞) (by simp)
  have sb : ContDiffAt ℝ ∞ B p:=contDiffAt_const.clm_comp (sd.clm_comp contDiffAt_const)
  have inv : ContDiffAt ℝ ∞ Ring.inverse (B p) := by
    rw [atp];exact contDiffAt_ringInverse ℝ (1 : (Vec k →L[ℝ] Vec k)ˣ)
  let Y:=fun y=>v-A (Ring.inverse (B y) (L (D y v)))
  have smooth : ContDiffAt ℝ ∞ Y p:=contDiffAt_const.sub (A.contDiff.contDiffAt.comp p
    ((inv.comp p sb).clm_apply (L.contDiff.contDiffAt.comp p (sd.clm_apply contDiffAt_const))))
  have mark : Y p=v:=by change v-A (Ring.inverse (B p) (L (fderiv ℝ S p v)))=v;rw [ker,map_zero,map_zero,map_zero,sub_zero]
  have units : ∀ᶠ y in 𝓝 p,IsUnit (B y):=sb.continuousAt.eventually (Units.isOpen.mem_nhds (atp.symm ▸ isUnit_one))
  refine ⟨Y,smooth,mark,?_⟩
  filter_upwards [rank,units] with y rk unit
  have cancel (u : Vec k) : Ring.inverse (B y) (B y u)=u := by
    exact congrArg (fun T : Vec k →L[ℝ] Vec k=>T u) (Ring.inverse_mul_cancel (B y) unit)
  have inj : Function.Injective ((D y).comp A) := by
    intro u w eq
    exact (cancel u).symm.trans ((congrArg (fun q=>Ring.inverse (B y) (L q)) eq).trans (cancel w))
  have sub : LinearMap.range ((D y).comp A).toLinearMap ≤ LinearMap.range (D y).toLinearMap := by
    rintro _ ⟨u,rfl⟩;exact ⟨A u,rfl⟩
  have dim:=LinearMap.finrank_range_of_inj (f:=((D y).comp A).toLinearMap) inj
  have same:=Submodule.eq_of_le_of_finrank_le sub (by simpa only [show Module.finrank ℝ (LinearMap.range (D y).toLinearMap)=k from rk,dim,Module.finrank_fin_fun] using le_refl k)
  obtain ⟨u,hit⟩:=(show D y v∈LinearMap.range ((D y).comp A).toLinearMap from same.symm ▸ ⟨v,rfl⟩)
  change D y (A u)=D y v at hit
  change D y (v-A (Ring.inverse (B y) (L (D y v))))=0
  rw [map_sub,←hit,show L (D y (A u))=B y u from rfl,cancel,sub_self]

/-- A regular physical state of rank one or two has a smooth local
kernel field nonzero throughout a neighborhood. The field is a section;
making such a section parallel is the outstanding integration step. -/
theorem physical_regular_kernel_section {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) {k : ℕ} (small : k<3)
    (rank : ∀ᶠ y in 𝓝 F.base.coords,Module.finrank ℝ (LinearMap.range (fderiv ℝ (physicalNetState d L) y).toLinearMap)=k) :
    let S:=physicalNetState d L
    ∃ Y : V → V,ContDiffAt ℝ ∞ Y F.base.coords ∧ ∀ᶠ y in 𝓝 F.base.coords,Y y≠0 ∧ fderiv ℝ S y (Y y)=0 := by
  intro S
  let D:=(fderiv ℝ S F.base.coords).toLinearMap
  have neq : LinearMap.ker D≠⊥ := by
    intro zero
    have dim:=LinearMap.finrank_range_of_inj (f:=D) (LinearMap.ker_eq_bot.mp zero)
    have t : Module.finrank ℝ (LinearMap.range D)=k:=rank.self_of_nhds
    have h : Module.finrank ℝ V=3:=by simp [V]
    omega
  obtain ⟨v,kv,nv⟩:=Submodule.exists_mem_ne_zero_of_ne_bot neq
  have sm : ContDiffAt ℝ ∞ S F.base.coords:=contDiffAt_pi.mpr (net_nine_smooth net.2.2.2.self_of_nhds.1 _ _)
  obtain ⟨Y,sy,mark,ker⟩:=net_constant_rank_kernel_section sm rank (show fderiv ℝ S F.base.coords v=0 from kv)
  exact ⟨Y,sy,(sy.continuousAt.eventually_ne (mark.trans_ne nv)).and ker⟩
end
end Ericksen.OneTwist
