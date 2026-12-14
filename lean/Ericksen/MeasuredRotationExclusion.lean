import Ericksen.RotationBallComparison
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane.CylinderModes
noncomputable section

/-- The printed ball-area argument applied to the actual spinning ruler in
any rigid pose. The measured three-clock metric gives continuity of the
shares; positivity, continuation, and area transfer supply the comparison. -/
theorem measured_rotation_cover_impossible (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) (g : Generator 0)
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i)
    (ratio : ∃ ε>0,∀ p i j,ε≤(S p).2 i/(S p).2 j) (an : ∀ z,AnalyticAt ℝ G z)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (spin : g.spin≠0) (pitch : screwSignedPitch g=0) : False := by
  obtain ⟨m,b,pb,pose⟩:=killing_rigid_screw_pose g spin
  rw [pitch] at pose
  obtain ⟨ag,vg,mg⟩:=killing_development_unpose G m g _ an pose vert
  have jets:=(developed_rotation_section_metric S w _ pb.ne' positive weights ag
    (fun z u v=>(mg z u v).trans (met z u v)) vg).2
  obtain ⟨ε,he,rat⟩:=ratio
  obtain ⟨δ,hd,share⟩:=killing_shares_uniform S w positive weights he rat
  exact rotation_ball_growth_contradiction _ _ (fun p=>(jets p).1) (fun p=>(jets p).2.1) pb.ne' hd
    (measured_killing_shares_continuous S w G positive weights (contDiff_iff_contDiffAt.mpr fun z=>(an z).contDiffAt) met)
    share (fun p=>(killing_shares_simplex S w p (positive p) weights).2) (fun p=>(jets p).2.2)
end
end Ericksen.OneTwist
