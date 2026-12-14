import Ericksen.FrameMotion

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Compatibility

/-- If the physical generator preserves a frame, differentiating its
frame expansion recovers the bracket contraction in the velocity slots
of Dᵢ. All differential assumptions are local at the marked point. -/
theorem preserved_frame_component_jet (e : Fin 3 → V → V) (u : V → Vec 3) (Y : V → V) (y : V)
    (i : Fin 3) (b : Fin 3 → Fin 3 → ℝ)
    (he : ∀ a,DifferentiableAt ℝ (e a) y) (hu : ∀ a,DifferentiableAt ℝ (fun z => u z a) y)
    (basis : LinearIndependent ℝ (fun k => e k y))
    (coord : Y =ᶠ[𝓝 y] assemble e u) (preserve : bracket (e i) Y y = 0)
    (brackets : ∀ a,bracket (e a) (e i) y = ∑ k,b a k • e k y) :
    ∀ k, along (e i) (fun z => u z k) y = ∑ a,u y a * b a k := by
  classical
  have dY := HasFDerivAt.sum (u := Finset.univ) fun a _ => (hu a).hasFDerivAt.smul (he a).hasFDerivAt
  have comm : bracket (e i) Y y =
      (∑ k,along (e i) (fun z => u z k) y • e k y) - ∑ a,u y a • bracket (e a) (e i) y := by
    change fderiv ℝ Y y (e i y) - fderiv ℝ (e i) y (Y y) = _
    rw [coord.fderiv_eq,coord.self_of_nhds]
    change fderiv ℝ (fun z => ∑ k,u z k • e k z) y (e i y) - _ = _
    rw [dY.fderiv]
    simp only [bracket,assemble,along,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,map_sum,map_smul,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  have totals : (∑ a,u y a • bracket (e a) (e i) y) = ∑ k,(∑ a,u y a * b a k) • e k y := by
    simp only [brackets,Finset.smul_sum,Finset.sum_smul,smul_smul]; exact Finset.sum_comm
  have zero : ∑ k,(along (e i) (fun z => u z k) y - ∑ a,u y a * b a k) • e k y = 0 := by
    simpa only [sub_smul,Finset.sum_sub_distrib,←totals,←comm] using preserve
  exact fun k => sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp basis) _ zero k)

end
end Ericksen.Plane
