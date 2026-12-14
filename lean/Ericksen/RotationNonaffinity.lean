import Ericksen.MatchedRotationClosure
import Ericksen.Affine

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix

/-- Either nonzero longitudinal force excludes an affine placement germ
for matched fields on an actual isochoric spectral chart. -/
theorem nonaffine_of_marked_slopes {d : V} (f : BasedFrame d) (s t : Generator 0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (nz : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨
      forceSlope (inverseCoord f.chart) t f.point≠0) : ¬affinePositive f.chart := by
  rintro ⟨L,b,_,N,op,mem,_,aff⟩
  have ib : inverseCoord f.chart f.point=f.chart.base.coords := congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have ct := (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds
    (f.chart.mapsTo _ f.chart.hasBase))).continuousAt
  have pull : Tendsto (inverseCoord f.chart) (𝓝 f.point) (𝓝 f.chart.base.coords) := ib ▸ ct.tendsto
  have fixed : spatialB f.chart =ᶠ[𝓝 f.point] (fun _ => L*L.transpose) := by
    filter_upwards [pull.eventually (op.mem_nhds mem)] with x hx
    change gradient f.chart.place (inverseCoord f.chart x)*(gradient f.chart.place (inverseCoord f.chart x)).transpose=_
    rw [gradientOnAffine _ _ _ op aff hx]
  have zero (S : V → Mat) (K : Mat) (eq : S =ᶠ[𝓝 f.point] fun _ => K) : divergence S f.point=0 := by
    rw [divergence_of_germ eq]
    funext i; simp [divergence,partialD]
  have adj := (inverse_gram_strain_germ f.chart f.inc.1).trans (fixed.mono fun x e => congrArg adjugate e)
  rcases nz with h|h
  · apply h
    have read : dot (divergence (spatialB f.chart) f.point) (t.field f.point)=_ :=
      (forward_slope_in_target f s t push).self_of_nhds
    exact read.symm.trans (by rw [zero _ _ fixed]; simp [dot])
  · apply h
    unfold forceSlope; rw [zero _ _ adj]; simp [dot]

end
end Ericksen.Plane
