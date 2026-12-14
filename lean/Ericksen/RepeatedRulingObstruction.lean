import Ericksen.RepeatedSphereCompatibility

namespace Ericksen.Repeated
open Filter Topology
noncomputable section

/-- Both unit-curvature equations and closed angular work exclude a nonzero
rank-one curvature at the mark of a radial chart. -/
theorem radial_rank_one_excluded {v m : SurfacePoint → SurfacePoint}
    {K B : SurfacePoint → ℝ} {p : SurfacePoint} {t : ℝ} (pos : 0 < t) (distinct : t ≠ 1)
    (smooth : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 3 K z ∧ ContDiffAt ℝ 2 B z ∧
      ContDiffAt ℝ 2 v z ∧ DifferentiableAt ℝ m z)
    (bracket : ∀ᶠ z in 𝓝 p, surfaceBracket v m z = K z • v z - B z • m z)
    (curvature : ∀ᶠ z in 𝓝 p,
      1 = -(surfaceRate v B z + B z ^ 2) - (surfaceRate m K z + K z ^ 2) ∧
      1 = -(surfaceRate v B z + B z ^ 2) - (surfaceRate m K z + K z ^ 2) / t ^ 2)
    (work : ∀ᶠ z in 𝓝 p, surfaceRate v K z + surfaceRate m B z + 2 * K z * B z = 0) :
    K p ≠ 0 → False := by
  intro nonzero
  refine nonzero (spherical_work_obstruction smooth bracket ?_).1
  filter_upwards [curvature, work] with z h closed
  obtain ⟨mk, vb⟩ := separate_spherical_curvatures pos distinct h.1 h.2
  exact ⟨mk, vb, by linarith⟩

end
end Ericksen.Repeated
