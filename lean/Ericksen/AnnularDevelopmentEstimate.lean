import Ericksen.PhysicalCompleteSections
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- The full cover energy at an arbitrary height, including the clock
shear. All three squared principal speeds acquire the same scale. -/
theorem full_cover_vector_energy (S : ℝ × ℝ → Vec 6 × V) (w z v : V) :
    let b:=sectionEnergyWeights S w (z 0,z 1)
    principalCoverMetric S 1 w z v v=Real.exp (-z 2)^2*
      (b 0*(v 0+v 2)^2+b 1*(v 1+v 2)^2+b 2*(v 2)^2) := by
  simp [principalCoverMetric,Fin.sum_univ_three,principalCoverRead,principalCoverSpeed,sectionEnergyWeights]
  ring

/-- One lower bound for every cover direction in terms of vertical
energy, uniformly at every height and without bounds on the speeds themselves. -/
theorem full_cover_transversality (S : ℝ × ℝ → Vec 6 × V) (w : V) (positive : ∀ p i,0<(S p).2 i)
    (weights : ∀ i,0<w i) {ε : ℝ} (he : 0<ε) (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) :
    ∃ c : ℝ,0<c ∧ ∀ z v,c*principalCoverMetric S 1 w z (basisVector 2) (basisVector 2)*dot v v≤
      principalCoverMetric S 1 w z v v := by
  obtain ⟨δ,hd,shares⟩:=uniform_section_energy_shares S w positive weights he ratio
  refine ⟨δ/5,by positivity,?_⟩
  intro z v
  let b:=sectionEnergyWeights S w (z 0,z 1)
  let T:=∑ j,b j
  let Q:=b 0*(v 0+v 2)^2+b 1*(v 1+v 2)^2+b 2*(v 2)^2
  have bn (i) : 0≤b i:=mul_nonneg (weights i).le (sq_nonneg _)
  have low:=section_residual_lower b hd.le bn (shares _) (v 0,v 1) (v 2)
  have third:=mul_le_mul_of_nonneg_right (shares (z 0,z 1) 2) (sq_nonneg (v 2))
  have extra : b 2*v 2^2≤Q:=by dsimp only [Q];linarith [mul_nonneg (bn 0) (sq_nonneg (v 0+v 2)), mul_nonneg (bn 1) (sq_nonneg (v 1+v 2))]
  change δ*T*((v 0)^2+(v 1)^2)≤4*Q at low
  change δ*T*v 2^2≤b 2*v 2^2 at third
  have raw : δ/5*T*dot v v≤Q := by
    rw [dot,Fin.sum_univ_three]
    linear_combination (1/5 : ℝ)*(low+third+extra)
  have vert : principalCoverMetric S 1 w z (basisVector 2) (basisVector 2)=Real.exp (-z 2)^2*T := by
    rw [full_cover_vector_energy];simp [basisVector,T,Fin.sum_univ_three,b]
  rw [vert,full_cover_vector_energy]
  exact (show δ/5*(Real.exp (-z 2)^2*T)*dot v v=Real.exp (-z 2)^2*(δ/5*T*dot v v) by ring).le.trans
    (mul_le_mul_of_nonneg_left raw (sq_nonneg _))

/-- Radius-weighted inverse derivative estimate for the actual development.
On each closed annulus it bounds every inverse differential independently
of the starting sheet. -/
theorem proper_development_annular_bound (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V)
    (g : Generator (-1)) (q : V) (pos : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i)
    {ε : ℝ} (he : 0<ε) (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 1 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (center : (outwardGenerator g).field q=0) :
    ∃ c : ℝ,0<c ∧ ∀ z v,c*dot (G z-q) (G z-q)*dot v v≤dot (fderiv ℝ G z v) (fderiv ℝ G z v) := by
  obtain ⟨c,pc,bound⟩:=full_cover_transversality S w pos weights he ratio
  refine ⟨c,pc,fun z v=>?_⟩
  have field:= (proper_field_energy_bounds (outwardGenerator g) q (G z) center).1
  rw [outward_generator_field,← vert z] at field
  have h:=met z (basisVector 2) (basisVector 2)
  change dotProduct _ _=_ at h
  change dot (G z-q) (G z-q)≤dotProduct (-_) (-_) at field
  rw [neg_dotProduct,dotProduct_neg,neg_neg,h] at field
  change _≤Tilt.derivativeMetric G z v v
  rw [met]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left field pc.le)
    (cartesian_energy_nonneg v)).trans (bound z v)
end
end Ericksen.OneTwist
