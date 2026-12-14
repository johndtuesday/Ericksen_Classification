import Ericksen.PhysicalKillingSection
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Phase
noncomputable section

/-- At height zero the Killing and proper rulers have exactly the same
three coframe squares. The Killing ruler is independent of height. -/
theorem killing_cover_zero_section (S : ℝ × ℝ → Vec 6 × V) (w z u v : V) :
    principalCoverMetric S 0 w z u v=principalCoverMetric S 1 w (coverPlaneSlice (z 0,z 1)) u v := by
  simp [principalCoverMetric,principalCoverSpeed,coverPlaneSlice]

/-- Uniform comparison of the full development derivative with the
Killing speed, also in the vertical clock direction. -/
theorem killing_development_coercive (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V)
    (g : Generator 0) (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i)
    {ε : ℝ} (he : 0<ε) (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) :
    ∃ c>0,∀ z v,c*dot (g.field (G z)) (g.field (G z))*dot v v≤dot (fderiv ℝ G z v) (fderiv ℝ G z v) := by
  obtain ⟨c,pc,bound⟩:=full_cover_transversality S w positive weights he ratio
  refine ⟨c,pc,fun z v=>?_⟩
  rw [←vert]
  change c*Tilt.derivativeMetric G z _ _*dot v v≤Tilt.derivativeMetric G z v v
  simp only [met,killing_cover_zero_section]
  exact bound _ _

/-- A positive lower bound for the squared Killing speed gives one global
lower bound for every Cartesian differential. The screw pitch supplies it in canonical coordinates. -/
theorem killing_development_uniform_derivative (G : V → V) (g : Generator 0) {c b : ℝ}
    (pc : 0<c) (pb : 0<b) (speed : ∀ z,b≤dot (g.field (G z)) (g.field (G z)))
    (bound : ∀ z v,c*dot (g.field (G z)) (g.field (G z))*dot v v≤dot (fderiv ℝ G z v) (fderiv ℝ G z v)) :
    0<c*b ∧ ∀ z v,(c*b)*dot v v≤dot (fderiv ℝ G z v) (fderiv ℝ G z v) :=
  ⟨mul_pos pc pb,fun z v=>(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (speed z) pc.le)
    (cartesian_energy_nonneg v)).trans (bound z v)⟩
end
end Ericksen.OneTwist
