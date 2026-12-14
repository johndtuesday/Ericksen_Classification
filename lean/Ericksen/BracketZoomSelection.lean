import Ericksen.MarkedPairedPolePressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On a compact closed ball, maximize bracket size times remaining distance to
the boundary. Positivity at the original center forces an interior maximizer and a
factor-two bound throughout its closed half-distance ball. -/
theorem bracket_boundary_maximum {X : Type*} [PseudoMetricSpace X] (B : X→ℝ) (o : X) (r : ℝ)
    (cp : IsCompact (closedBall o r)) (pr : 0<r) (po : 0<B o) (cont : ContinuousOn B (closedBall o r)) :
    ∃ z∈ball o r,let ρ:=r-dist z o
      0<B z ∧ B o*r≤B z*ρ ∧
      (∀ y∈closedBall o r,B y*(r-dist y o)≤B z*ρ) ∧
      closedBall z (ρ/2) ⊆ ball o r ∧ ∀ x∈closedBall z (ρ/2),B x≤2*B z := by
  let w:=fun y=>B y*(r-dist y o)
  have co : o∈closedBall o r:=mem_closedBall_self pr.le
  have cw : ContinuousOn w (closedBall o r):=cont.mul (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨z,hz,m⟩:=cp.exists_isMaxOn ⟨o,co⟩ cw
  have major : B o*r≤B z*(r-dist z o):=by simpa [w] using m co
  have pd : 0<r-dist z o:=by
    apply lt_of_le_of_ne (sub_nonneg.mpr hz)
    intro eq;rw [←eq,mul_zero] at major;exact (not_le_of_gt (mul_pos po pr)) major
  have bz : 0<B z:=pos_of_mul_pos_left ((mul_pos po pr).trans_le major) pd.le
  have bound {x : X} (hx : x∈closedBall z ((r-dist z o)/2)) : dist x o≤dist z o+(r-dist z o)/2:=
    (dist_triangle x z o).trans (by linarith [show dist x z≤_ from hx])
  have sub : closedBall z ((r-dist z o)/2) ⊆ ball o r:=fun x hx=>by
    apply mem_ball.mpr;linarith [bound hx]
  refine ⟨z,mem_ball.mpr (by linarith),bz,major,fun y hy=>m hy,sub,?_⟩
  intro x hx
  have mx:=m (ball_subset_closedBall (sub hx))
  change B x*(r-dist x o)≤B z*(r-dist z o) at mx
  apply le_of_not_gt;intro bad
  have half : (r-dist z o)/2≤r-dist x o:=by linarith [bound hx]
  have px : 0≤B x:=by linarith
  nlinarith [mul_le_mul_of_nonneg_left half px,mul_pos (sub_pos.mpr bad) pd]

/-- The exact archived selection proposition in the repository's Cartesian product metric. -/
theorem bracket_zoom_selection (B : V→ℝ) (o : V) (r : ℝ) (pr : 0<r) (po : 0<B o)
    (cont : ContinuousOn B (closedBall o r)) :
    ∃ z∈ball o r,let ρ:=r-dist z o
      0<B z ∧ B o*r≤B z*ρ ∧ ∀ x∈closedBall z (ρ/2),B x≤2*B z := by
  obtain ⟨z,hz,p,m,_,_,bd⟩:=bracket_boundary_maximum B o r (isCompact_closedBall o r) pr po cont
  exact ⟨z,hz,p,m,bd⟩

end
end Ericksen.Plane.Dilation
