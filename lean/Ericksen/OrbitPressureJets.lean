import Ericksen.CartesianOrbitVelocity
import Ericksen.PhysicalStressBalances

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- Both physical stress divergences contracted with the source Killing field
are locally constant in the original Cartesian coordinates. The inverse law
uses the Piola current of the inverse placement on each rebased chart. -/
theorem original_slope_germ {d : V} (f : BasedFrame d) (s t : Generator 0) (push : forwardMatch f s t) (b : Bool) :
    (fun x => dot (divergence (jetStress b ∘ pullMetric (placed f.chart)) x) (s.field x)) =ᶠ[𝓝 f.chart.base.coords]
      fun _ => if b then forceSlope (inverseCoord f.chart) t f.point else forceSlope (placed f.chart) s f.chart.base.coords := by
  obtain ⟨sf,tf⟩ := slopes_on_rebase f s t push
  have near : Tendsto (placed f.chart) (𝓝 f.chart.base.coords) (𝓝 f.point) :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.tendsto
  filter_upwards [sf,near.eventually tf,based_meridian_rebase f,eventually_eventually_nhds.mpr push] with x sx tx re mp
  obtain ⟨hx,g,c,_⟩ := re
  have matchG : forwardMatch g s t := by unfold forwardMatch; rw [c]; exact mp
  have hz := original_stress_slopes g s t matchG b
  unfold BasedFrame.point at hz
  rw [c] at hz
  cases b
  · exact hz.trans sx
  · exact hz.trans tx

/-- The pressure slope in a fixed Cartesian patch has an affine orbit arm.
Its dependence on the off-base coordinate is needed for the differentiated laws. -/
def movingSlope (G : ℝ) (b : Bool) (q : V × StrainOne) :=
  Real.sqrt G*((1+q.1 0)*forceReading b 1 q.2-q.1 1*forceReading b 0 q.2)

/-- Both forward and inverse affine-arm contractions are analytic functions of point and first jet. -/
theorem moving_slope_analytic (G : ℝ) (b : Bool) (q : V × StrainOne) : AnalyticAt ℝ (movingSlope G b) q := by
  have a (i : Fin 3) := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt q.1).comp analyticAt_fst (x:=q)
  exact analyticAt_const.mul (((analyticAt_const.add (a 0)).mul ((force_reading_analytic _ _ _).comp analyticAt_snd)).sub
    ((a 1).mul ((force_reading_analytic _ _ _).comp analyticAt_snd)))

/-- The fixed-ruler force contraction is exactly the unscaled matched pressure
slope on the whole local material patch; both branches use the original pressures. -/
theorem measured_slope_germ {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (ns : s.spin≠0) (pure : dot s.spin s.translation=0) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin) (b : Bool) :
    let G := dot s.spin s.spin
    let D : Mat := physicalDirections f s r
    let C := placementStrain (cartesianPlacement f r D)
    (fun z => movingSlope G b (z,extendJet (fun a _ => basisVector a) C z)) =ᶠ[𝓝 (0:V)]
      fun _ => if b then forceSlope (inverseCoord f.chart) t f.point else forceSlope (placed f.chart) s f.chart.base.coords := by
  intro G D C
  have ort := mul_eq_one_comm.mp ((gram_unit_matrix _).mp (physical_directions_gram f s hr ns pure pos inj rad))
  have near := (ruler_point_derivative f.chart.base.coords r D 0).continuousAt.tendsto
  rw [ruler_point_zero] at near
  filter_upwards [normalized_force_germ f b hr.ne' D ort,normalized_gram_smooth f hr.ne' D,
    near.eventually (original_slope_germ f s t push b)] with z force smooth slope
  let F := divergence (jetStress b ∘ pullMetric (placed f.chart)) (rulerPoint f.chart.base.coords r D z)
  rw [←slope]
  change Real.sqrt G*((1+z 0)*forceReading b 1 _-z 1*forceReading b 0 _)=dot F _
  rw [measured_force _ C (smooth.differentiableAt (by simp)),measured_force _ C (smooth.differentiableAt (by simp)),
    force,force,physical_orbit_arrow f s hr.ne' ns pure z]
  have L : Cartesian.linear D.transpose (orbitArrow z)=(1+z 0) • D 1-z 1 • D 0 := by
    ext i; simp [orbitArrow,Cartesian.linear_apply,mulVec,dotProduct,Fin.sum_univ_three]; ring
  rw [L]
  change Real.sqrt G*((1+z 0)*(r*dotProduct F (D 1))-z 1*(r*dotProduct F (D 0)))=
    dotProduct F ((Real.sqrt G*r) • ((1+z 0) • D 1-z 1 • D 0))
  rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul]; simp only [smul_eq_mul]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed Cartesian partial of a reading which also depends explicitly on the offset. -/
def offsetPartial (F : V × E → ℝ) (a : Fin 3) (q : V × MaterialJet E) :=
  fderiv ℝ F (q.1,q.2.1) (basisVector a,q.2.2 a)

/-- The differentiated offset-dependent reading is analytic wherever its defining reading is analytic. -/
theorem offset_partial_analytic (F : V × E → ℝ) (a : Fin 3) {q : V × MaterialJet E}
    (af : AnalyticAt ℝ F (q.1,q.2.1)) : AnalyticAt ℝ (offsetPartial F a) q := by
  have coord := ((ContinuousLinearMap.proj a : (Fin 3 → E) →L[ℝ] E).analyticAt _).comp
    (analyticAt_snd.comp analyticAt_snd) (x:=q)
  have base : AnalyticAt ℝ (fun t : V × MaterialJet E => (t.1,t.2.1)) q :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have vel : AnalyticAt ℝ (fun t : V × MaterialJet E => (basisVector a,t.2.2 a)) q := analyticAt_const.prod coord
  exact ((ContinuousLinearMap.id ℝ ((V × E) →L[ℝ] ℝ)).analyticAt_bilinear _).comp
    (((af.fderiv.comp (f:=fun t : V × MaterialJet E => (t.1,t.2.1)) (x:=q) base)).prod vel)

/-- The offset derivative includes both the derivative of the arm and the derivative of the stress. -/
theorem offset_partial_chain (F : V × E → ℝ) (C : V → E) (a : Fin 3) {z : V}
    (af : DifferentiableAt ℝ F (z,C z)) (dc : DifferentiableAt ℝ C z) :
    offsetPartial F a (z,extendJet (fun i _ => basisVector i) C z)=
      fderiv ℝ (fun y => F (y,C y)) z (basisVector a) := by
  have chain := af.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk dc.hasFDerivAt)
  rw [show fderiv ℝ (fun y => F (y,C y)) z=_ from chain.fderiv]; rfl

/-- The ordered material jet of a smooth germ remains smooth at every finite level. -/
theorem physical_extend_smooth {C : V → E} {z : V} (s : ContDiffAt ℝ ∞ C z) :
    ContDiffAt ℝ ∞ (extendJet (fun a _ => basisVector a) C) z :=
  s.prodMk (contDiffAt_pi.mpr fun a => (s.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

/-- A locally constant offset-dependent first-jet quantity has zero first and
second Cartesian derivatives in the measured third jet, for each ordered pair. -/
theorem constant_offset_jets (F : V × E → ℝ) (C : V → E) (c : ℝ) {o : V}
    (af : ∀ q,AnalyticAt ℝ F q) (smooth : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ C z)
    (eq : (fun z => F (z,C z)) =ᶠ[𝓝 o] fun _ => c) (i j : Fin 3) :
    let J := extendJet (fun a _ => basisVector a) C
    offsetPartial F i (o,J o)=0 ∧
      offsetPartial (offsetPartial F i) j (o,extendJet (fun a _ => basisVector a) J o)=0 := by
  intro J
  have one : (fun z => offsetPartial F i (z,J z)) =ᶠ[𝓝 o] fun _ => 0 := by
    filter_upwards [smooth,eq.eventuallyEq_nhds] with z sm hz
    rw [offset_partial_chain _ _ _ (af _).differentiableAt (sm.differentiableAt (by simp)),hz.fderiv_eq]
    simp
  refine ⟨one.self_of_nhds,?_⟩
  rw [offset_partial_chain _ J _ (offset_partial_analytic _ _ (af _)).differentiableAt
    ((physical_extend_smooth smooth.self_of_nhds).differentiableAt (by simp)),one.fderiv_eq]; simp

end
end Ericksen.Plane.CylinderModes
