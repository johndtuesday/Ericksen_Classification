import Ericksen.RealStateSection

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility
open scoped ContDiff

/-- A lower bound witnessed by the rank at the mark survives on a
neighborhood of a smooth real map, in finite Cartesian dimensions. -/
theorem state_rank_lower_near {m n k : ℕ} (F : Vec m → Vec n) (a : Vec m)
    (sm : ContDiffAt ℝ ∞ F a) (rank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F a).toLinearMap)=k) :
    ∀ᶠ z in 𝓝 a,k≤Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) := by
  obtain ⟨A,L,left⟩ := state_rank_splitting _ rank
  have c : ContinuousAt (fun z => (fderiv ℝ F z).comp A) a :=
    ((sm.fderiv_right (m:=0) (by simp)).clm_comp contDiffAt_const).continuousAt
  have inj : Function.Injective ((fderiv ℝ F a).comp A) := by
    intro v w eq; exact (left v).symm.trans ((congrArg L eq).trans (left w))
  filter_upwards [c.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds inj)] with z hz
  let D := (fderiv ℝ F z).toLinearMap
  let M := D.rangeRestrict.comp A.toLinearMap
  have mono : Function.Injective M := fun _ _ eq => hz (congrArg Subtype.val eq)
  simpa [M,D] using LinearMap.finrank_le_finrank_of_injective mono

/-- On a three-dimensional source a persistent nonzero null direction at
a rank-two mark spans the exact kernel throughout a smaller neighborhood. -/
theorem state_rank_two_kernel_near (F : V → Vec 17) (a : V) (v : V → V)
    (sm : ContDiffAt ℝ ∞ F a) (rank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F a).toLinearMap)=2)
    (law : ∀ᶠ z in 𝓝 a,v z≠0 ∧ fderiv ℝ F z (v z)=0) :
    ∀ᶠ z in 𝓝 a,Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap)=2 ∧
      LinearMap.ker (fderiv ℝ F z).toLinearMap=Submodule.span ℝ {v z} := by
  filter_upwards [state_rank_lower_near F a sm rank,law] with z lower hv
  let D := (fderiv ℝ F z).toLinearMap
  have inc : Submodule.span ℝ {v z} ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr; rintro x (rfl : x=v z); exact hv.2
  have line := finrank_span_singleton (K:=ℝ) hv.1
  have one := Submodule.finrank_mono inc
  have dims := D.finrank_range_add_finrank_ker
  change 2≤Module.finrank ℝ (LinearMap.range D) at lower
  rw [show Module.finrank ℝ V=3 by simp [V,Vec]] at dims
  change Module.finrank ℝ (LinearMap.range D)=2 ∧ LinearMap.ker D=Submodule.span ℝ {v z}
  exact ⟨by omega,(Submodule.eq_of_le_of_finrank_eq inc (by omega)).symm⟩

end
end Ericksen.Plane
