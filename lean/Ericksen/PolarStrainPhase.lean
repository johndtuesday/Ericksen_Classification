import Ericksen.PolarPairedSectionReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Compute both transverse components of the relative orbit covector using
the pullback metric M and the physical source velocity u. -/
def poleGramPhase (M : Mat) (u : V) : P :=
  fun i=>M.mulVec u i.castSucc/dot u (M.mulVec u)-u i.castSucc/dot u u

/-- The actual matched placement gives the Gram phase at its incompressible
physical mark. All target velocities and derivatives are eliminated. -/
theorem pole_phase_from_strain (F : V→V) (Y D : Generator 1) (x : V)
    (df : DifferentiableAt ℝ F x) (vol : (jac F x).det=1)
    (matchF : fderiv ℝ F x (Y.field x)=D.field (F x)) :
    (fun i=>poleCartesianPhase F Y D x (basisVector i))=poleGramPhase (inverseStrain F x)⁻¹ (Y.field x) := by
  rw [pole_strain_pullback F x df vol]
  funext i
  let w:=sliceMap (basisVector i)
  have e : w=basisVector i.castSucc:=by ext j;fin_cases i <;> fin_cases j <;> rfl
  change poleVelocityForm (D.field (F x)) (fderiv ℝ F x w)-poleVelocityForm (Y.field x) w=_
  rw [pole_velocity_form_apply,pole_velocity_form_apply,←matchF,
    show dot (fderiv ℝ F x (Y.field x)) (fderiv ℝ F x w)=dot (fderiv ℝ F x w) (fderiv ℝ F x (Y.field x)) from dotProduct_comm ..,
    pole_metric_pair F x w _ df,pole_metric_pair F x _ _ df,e]
  simp [poleGramPhase,dot,basisVector]

/-- In the actual development every unit-section amplitude is a function
of the reciprocal tracked strain and the source proper field in the posed
ruler. This equality holds at arbitrary lifted longitude. -/
theorem pole_developed_gram_phase {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z)) (y : V) :
    poleDevelopedCartesian g y=poleGramPhase
      (inverseStrain (placed (g.frame y).chart) (tubeLogPosition y))⁻¹ ((polarRulerGenerator c.material U).field (tubeLogPosition y)) := by
  let f:=g.frame y
  have df : DifferentiableAt ℝ (placed f.chart) f.chart.base.coords:=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
  obtain ⟨V,_,mem,_,iso⟩:=f.inc.1
  have res:=pole_phase_from_strain (placed f.chart) (polarRulerGenerator c.material U) c.spatial f.chart.base.coords
    df (iso _ mem) (developed_frame_match g sc cd ort det spin phys y).self_of_nhds
  rw [show f.chart.base.coords=tubeLogPosition y from g.mark y] at res
  exact res

/-- Continuity of the two physical readings holds when both squared speed
denominators at the limiting matrix and velocity are nonzero. -/
theorem pole_gram_phase_tendsto {M : ℕ→Mat} {u : ℕ→V} {A : Mat} {v : V}
    (mat : Tendsto M atTop (𝓝 A)) (vel : Tendsto u atTop (𝓝 v)) (src : dot v v≠0) (tgt : dot v (A.mulVec v)≠0) :
    Tendsto (fun n=>poleGramPhase (M n) (u n)) atTop (𝓝 (poleGramPhase A v)) := by
  have mv : Tendsto (fun n=>(M n).mulVec (u n)) atTop (𝓝 (A.mulVec v)):=by
    apply tendsto_pi_nhds.mpr;intro i
    exact (show Tendsto (fun n=>∑ j, M n i j*u n j) atTop (𝓝 (∑ j,A i j*v j)) from tendsto_finset_sum Finset.univ fun j _=>((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp mat i) j).mul (tendsto_pi_nhds.mp vel j)))
  have dp {b : ℕ→V} {w : V} (bv : Tendsto b atTop (𝓝 w)) : Tendsto (fun n=>dot (u n) (b n)) atTop (𝓝 (dot v w)):=
    tendsto_finset_sum _ fun j _=>(tendsto_pi_nhds.mp vel j).mul (tendsto_pi_nhds.mp bv j)
  exact tendsto_pi_nhds.mpr fun i=>((tendsto_pi_nhds.mp mv i.castSucc).div (dp mv) tgt).sub
    ((tendsto_pi_nhds.mp vel i.castSucc).div (dp vel) src)

/-- An axial velocity along an eigenline has zero transverse phase
independently of its sign and of the transverse metric block. -/
theorem pole_gram_phase_axial (M : Mat) (a v : ℝ) (axis : M.mulVec (basisVector 2)=a • basisVector 2) :
    poleGramPhase M (v • basisVector 2)=0 := by
  ext i;fin_cases i <;> simp [poleGramPhase,mulVec_smul,axis,basisVector]

end
end Ericksen.Plane.Dilation
