import Ericksen.MaterialFlowAcceleration

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Plane.applied_limit from Ericksen.MovingCurveJets

/-- The moving finite material basis recovers the full label-time acceleration
from a convergent lifted velocity and vanishing observed acceleration. The
limiting equation retains the Hessian of the actual limiting material section. -/
theorem material_lift_acceleration_limit {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder) (Y : Generator 1)
    (p : V) (cen : Y.field p=0) (nz : ∀ n,brackets (g n).state≠0)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (φ : ℕ → ℕ) (mono : StrictMono φ) (X h : ℕ → ℝ → V) (w v : V)
    (based : ∀ n,h n 0=sliceMap m.label) (reg : ∀ n,ContDiffAt ℝ 2 (h n) 0)
    (agree : ∀ᶠ n in atTop,properSectionFlow (sourceOrbitSlice Q m.toMarkedCylinder (φ n)) Y p ∘ h n =ᶠ[𝓝 0] X n)
    (liftVel : Tendsto (fun n=>deriv (h n) 0) atTop (𝓝 w))
    (vel : Tendsto (fun n=>deriv (X n) 0) atTop (𝓝 v))
    (acc : Tendsto (fun n=>deriv (deriv (X n)) 0) atTop (𝓝 0)) :
    ∃ a : V,Tendsto (fun n=>deriv (deriv (h n)) 0) atTop (𝓝 a) ∧
      fderiv ℝ (fderiv ℝ m.sourceOffset) m.label (orbitProjection w) (orbitProjection w)+
      fderiv ℝ m.sourceOffset m.label (orbitProjection a)+a 2 • Q.u=0 := by
  let S n:=sourceOrbitSlice Q m.toMarkedCylinder (φ n)
  let F n:=(S n).position
  let Vn n:=deriv (h n) 0
  let b n:=orbitProjection (Vn n)
  let b₀:=orbitProjection w
  let H:=fderiv ℝ (fderiv ℝ m.sourceOffset) m.label b₀ b₀
  let j n:=fderiv ℝ (F n) m.label (b n)
  let A n:=(properOrbitReading Y (S n) m.label).axes m.label
  let dev:=sourceSectionDevelopment m B 0 0 nz
  have mark : m.label∈ball m.label B.radius:=mem_ball_self B.positive
  have lb : Tendsto b atTop (𝓝 b₀):=orbitProjection.continuous.continuousAt.tendsto.comp liftVel
  have values y (hy : y∈ball m.label B.radius) : Tendsto (fun n=>F n y) atTop (𝓝 (m.sourceOffset y)):=
    (B.material.tendsto_at (ball_subset_closedBall hy)).comp mono.tendsto_atTop
  have sm : ContDiffAt ℝ 2 m.sourceOffset m.label:=(m.offsets_smooth.1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).contDiffAt
  have hess:=material_section_hessian isOpen_ball ((B.jets 3).1.reindex φ) values mark sm lb
  have lj := Ericksen.Plane.applied_limit (derivative_limit_of_jets isOpen_ball ((B.jets 2).1.reindex φ) values mark) lb
  have lt:=tendsto_pi_nhds.mp liftVel (2 : Fin 3)
  have δ:=small.comp mono.tendsto_atTop
  have e₁:=lt.smul (δ.smul ((properIncrement Y).continuous.continuousAt.tendsto.comp lj))
  have e₂:=lt.smul (δ.smul ((properIncrement Y).continuous.continuousAt.tendsto.comp vel))
  let obs n:=deriv (deriv (X n)) 0-fderiv ℝ (fderiv ℝ (F n)) m.label (b n) (b n)-
    Vn n 2 • ((S n).scale • properIncrement Y (j n))-Vn n 2 • ((S n).scale • properIncrement Y (deriv (X n) 0))
  have lim : Tendsto obs atTop (𝓝 (-H)):=by
    simpa only [zero_sub,zero_smul,smul_zero,sub_zero] using (((acc.sub hess).sub e₁).sub e₂)
  have eq : ∀ᶠ n in atTop,(A n).mulVec (deriv (deriv (h n)) 0)=obs n:=by
    filter_upwards [agree] with n he
    have row:=material_flow_acceleration (S n) Y p cen m.label (dev.based (φ n))
      (inv_ne_zero (norm_ne_zero_iff.mpr (nz _))) ((B.jets 2).1.regular (φ n) _ mark) (X n) (h n) (based n) (reg n) he
    dsimp only [obs];rw [row];abel
  obtain ⟨J,nd,mat,act⟩:=proper_material_basis_limit m B Y nz small cu
  obtain ⟨dd,back⟩:=proper_moving_basis_coefficients (mat.comp mono.tendsto_atTop) nd lim eq
  refine ⟨_,dd,?_⟩
  rw [act] at back
  change H+_+_=0
  rw [add_assoc,back,add_neg_cancel]

end
end Ericksen.Plane.Dilation
