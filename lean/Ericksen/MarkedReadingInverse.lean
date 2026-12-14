import Ericksen.DirectorFrameReadings
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian
open scoped ContDiff
noncomputable section

/-- Invert a coordinate reading smooth at the mark with nonsingular Cartesian
Jacobian. The inverse has the same pointwise infinite-order regularity. -/
theorem marked_reading_inverse {f : V → V} {z : V} (sf : ContDiffAt ℝ ∞ f z)
    (pos : (jac f z).det≠0) :
    ∃ e : PartialHomeomorph V V, (e : V → V)=f ∧ z∈e.source ∧ ContDiffAt ℝ ∞ e.symm (f z) := by
  let J := fderiv ℝ f z
  have unit : IsUnit (jac f z) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr pos)
  have act : (jac f z).mulVec=J := funext (mat_action _ _)
  let L := (LinearEquiv.ofBijective J.toLinearMap ⟨act ▸ Matrix.mulVec_injective_iff_isUnit.mpr unit,
    act ▸ Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv
  have df : HasFDerivAt f (L : V →L[ℝ] V) z := (sf.differentiableAt (by decide)).hasFDerivAt
  exact ⟨sf.toPartialHomeomorph f df (by decide),rfl,sf.mem_toPartialHomeomorph_source df (by decide),
    sf.to_localInverse df (by decide)⟩

/-- Differentiating the inverse identity on an open domain gives left
cancellation of the two actual derivatives in every direction. -/
theorem marked_derivative_cancel (e : PartialHomeomorph V V) {y : V} (hy : y∈e.source)
    (de : DifferentiableAt ℝ e y) (ds : DifferentiableAt ℝ e.symm (e y)) (v : V) :
    fderiv ℝ (e.symm : V → V) (e y) (fderiv ℝ (e : V → V) y v)=v := by
  have law : (e.symm : V → V) ∘ e =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (e.open_source.mem_nhds hy) fun x hx => e.left_inv hx
  have d := DFunLike.congr_fun (law.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_comp y ds de,fderiv_id] at d
  exact d
end
end Ericksen.Variable
