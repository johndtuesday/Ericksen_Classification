import Ericksen.GlobalRadiusHeightSection
import Ericksen.RotationSectionObstruction
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane.CylinderModes
noncomputable section

/-- The specific radius-height map of the canonically posed development
covers the whole open half-plane exactly once under the uniform ratio bound. -/
theorem developed_rotation_global_section (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) {b : ℝ}
    (spin : b≠0) (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i) {ε : ℝ} (he : 0<ε)
    (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) (an : ∀ z,AnalyticAt ℝ G z)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=(netCanonicalScrew b 0).field (G z)) :
    ∃ H : (ℝ × ℝ) ≃ₜ RadiusHeightPlane,∀ p,(H p).val=developedRotationSection G p := by
  obtain ⟨δ,hd,share⟩:=killing_shares_uniform S w positive weights he ratio
  have jets:=(developed_rotation_section_metric S w G spin positive weights an met vert).2
  apply radius_height_global_homeomorphism _ (fun p=>(jets p).1) (fun p=>(jets p).2.1)
    (mul_pos (sq_pos_of_ne_zero spin) (sq_pos_of_pos hd))
  exact radius_height_lower_of_metric _ _ spin hd (fun p=>(jets p).2.1) share
    (fun p=>(killing_shares_simplex S w p (positive p) weights).2)
    (fun p h=>by simpa only [sectionEnergy,pow_two] using (jets p).2.2 h h)

/-- No uniformly comparable rotating ruler with zero signed pitch can
develop on the entire three-clock cover in any rigid pose. -/
theorem pure_rotation_cover_impossible (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) (g : Generator 0)
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i)
    (ratio : ∃ ε>0,∀ p i j,ε≤(S p).2 i/(S p).2 j) (an : ∀ z,AnalyticAt ℝ G z)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (spin : g.spin≠0) (pitch : screwSignedPitch g=0) : False := by
  obtain ⟨ε,he,rat⟩:=ratio
  obtain ⟨m,b,pb,pose⟩:=killing_rigid_screw_pose g spin
  rw [pitch] at pose
  obtain ⟨ag,vg,mg⟩:=killing_development_unpose G m g _ an pose vert
  have jets:=(developed_rotation_section_metric S w _ pb.ne' positive weights ag
    (fun z u v=>(mg z u v).trans (met z u v)) vg).2
  obtain ⟨δ,hd,share⟩:=killing_shares_uniform S w positive weights he rat
  exact uniform_rotation_section_impossible _ _ (contDiff_iff_contDiffAt.mpr fun p=>(jets p).1.contDiffAt)
    (fun p=>(jets p).2.1) pb.ne' hd share (fun p=>(killing_shares_simplex S w p (positive p) weights).2)
    (fun p=>(jets p).2.2)

/-- Every uniformly comparable global rate-zero ruler is translational:
combining this result with the marked nontranslation argument excludes the pair. -/
theorem uniform_killing_spin_zero (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) (g : Generator 0)
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i) {ε : ℝ} (he : 0<ε)
    (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) (an : ∀ z,AnalyticAt ℝ G z)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) : g.spin=0 := by
  by_contra spin
  exact pure_rotation_cover_impossible S w G g positive weights ⟨ε,he,ratio⟩ an met vert spin
    (spinning_cover_pitch_zero S w G g spin positive weights he ratio an met vert)
end
end Ericksen.OneTwist
