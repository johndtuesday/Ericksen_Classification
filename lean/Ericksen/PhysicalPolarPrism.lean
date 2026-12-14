import Ericksen.LiftedProjectorReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

local instance : NormedAddCommGroup Mat := inferInstanceAs (NormedAddCommGroup (Fin 3→V))
local instance : NormedSpace ℝ Mat := inferInstanceAs (NormedSpace ℝ (Fin 3→V))
open scoped ContDiff

/-- Test the global pressure along an angular line on either oriented physical slab.
Only the differential at the current label and positivity of physical radius enter. -/
theorem polar_prism_pressure_velocity (P : V→ℝ) (L : V →L[ℝ] ℝ) (b k t r z : ℝ) (p : 0<b*r)
    (dp : HasFDerivAt P (L.comp (fderiv ℝ tubeLogPosition (polarPrismLabel b k (t,r,z)))) (polarPrismLabel b k (t,r,z))) :
    HasDerivAt (fun s=>P (polarPrismLabel b k (s,r,z))) (L ((b*r) • tubeAngularUnit t)) t := by
  have dl : HasDerivAt (fun s=>polarPrismLabel b k (s,r,z)) (basisVector 1) t:=by
    apply hasDerivAt_pi.mpr;intro j;fin_cases j
    · simpa [polarPrismLabel,basisVector] using hasDerivAt_const t (Real.log (b*r))
    · simpa [polarPrismLabel,basisVector] using hasDerivAt_id' t
    · simpa [polarPrismLabel,basisVector] using hasDerivAt_const t (k*z)
  have h:=(tube_log_position_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t dl
  have eq:=h.unique (((cylindrical_path_rates (b*r) t (k*z)).2.1).congr_of_eventuallyEq
    (Eventually.of_forall fun s=>(polar_prism_label_regular b k (s,r,z) p).2))
  have path:=dp.comp_hasDerivAt t dl
  rw [ContinuousLinearMap.comp_apply,eq] at path
  exact path

/-- Actual angular equilibrium on the scaled prism, with the two Cartesian shears
sampled from the coherent family. The axial sign appears twice and cancels. -/
theorem physical_prism_angular_rate {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (i : Fin 3) (P : V→ℝ) (b k t r z : ℝ) (pk : k*k=1) (p : 0<b*r)
    (dp : let x:=polarPrismLabel b k (t,r,z)
          HasFDerivAt P ((forceForm (materialProjectorStress d (placed (g.frame x).chart) i) (tubeLogPosition x)).comp (fderiv ℝ tubeLogPosition x)) x) :
    let R:=polarPrismRows g i b k
    HasDerivAt (fun s=>P (polarPrismLabel b k (s,r,z))-R (s,r,z) 1)
       (r*deriv (fun u=>R (t,u,z) 0) r+2*R (t,r,z) 0+b*r*deriv (fun v=>R (t,r,v) 2) z) t := by
  intro R
  let y:=(t,r,z)
  let x:=polarPrismLabel b k y
  let f:=g.frame x
  let B:=materialProjectorStress d (placed f.chart) i
  have pos : tubeLogPosition x=cyl (b*r) t (k*z):=(polar_prism_label_regular b k y p).2
  have ox : cyl (b*r) t (k*z)∈f.chart.source:=by rw [←pos,←g.mark];exact f.chart.hasBase
  have ds : DifferentiableAt ℝ B (cyl (b*r) t (k*z)):=differentiableAt_pi.mpr fun a=>differentiableAt_pi.mpr fun j=>
    (material_projector_smooth d f.chart i a j ox).differentiableAt (by simp)
  let L:=forceForm B (tubeLogPosition x)
  have sy : ∀ᶠ v in 𝓝 (cyl (b*r) t (k*z)),(B v).transpose=B v:=Eventually.of_forall fun v=>material_projector_symmetric _ _ _ _
  have bal (v : V) : fderiv ℝ L (cyl (b*r) t (k*z)) v=dot (divergence B (cyl (b*r) t (k*z))) v:=by
    rw [L.fderiv];dsimp only [L];rw [pos,forceForm_eval]
  have eq:=cartesian_polar_pressure_law B L (b*r) t (k*z) p ds sy L.differentiableAt bal
  obtain ⟨ar,jt,hz⟩:=polar_column_reading_partials B (b*r) t (k*z) ds
  have pc:=polar_prism_pressure_velocity P L b k t r z p dp
  have tc : ContinuousAt (fun s : ℝ=>(s,r,z)) t:=continuousAt_id.prodMk continuousAt_const
  have rc : ContinuousAt (fun s : ℝ=>(t,s,z)) r:=continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  have zc : ContinuousAt (fun s : ℝ=>(t,r,s)) z:=continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  have near:=polar_prism_rows_germ g i b k y p
  have jr : (fun s=>R (s,r,z) 1) =ᶠ[𝓝 t] fun s=>polarColumnReadings B (b*r) s (k*z) 1:=(near.comp_tendsto tc.tendsto).fun_comp (fun v=>v 1)
  have rr : (fun s=>R (t,s,z) 0) =ᶠ[𝓝 r] fun s=>polarColumnReadings B (b*s) t (k*z) 0:=(near.comp_tendsto rc.tendsto).fun_comp (fun v=>v 0)
  have zr : (fun s=>R (t,r,s) 2) =ᶠ[𝓝 z] fun s=>k*polarColumnReadings B (b*r) t (k*s) 2:=(near.comp_tendsto zc.tendsto).fun_comp (fun v=>v 2)
  have ra:=(ar.comp r ((hasDerivAt_id' r).const_mul b)).congr_of_eventuallyEq rr
  have za:=((hz.comp z ((hasDerivAt_id' z).const_mul k)).const_mul k).congr_of_eventuallyEq zr
  have lp:=L.hasFDerivAt.comp_hasDerivAt t (cylindrical_path_rates (b*r) t (k*z)).2.1
  have same:=(lp.sub jt).unique eq
  apply (pc.sub (jt.congr_of_eventuallyEq jr)).congr_deriv
  have center : R (t,r,z) 0=polarColumnReadings B (b*r) t (k*z) 0:=rr.self_of_nhds
  rw [ra.deriv,za.deriv,center]
  change L ((b*r) • tubeAngularUnit t)-_= _ at same ⊢
  rw [same];change b*r*deriv (fun s=>polarColumnReadings B s t (k*z) 0) (b*r)+2*polarColumnReadings B (b*r) t (k*z) 0+b*r*deriv (fun s=>polarColumnReadings B (b*r) t s 2) (k*z)=_
  rw [ar.deriv,hz.deriv];linear_combination (-(b*r)* (dot (basisVector 2) (((fderiv ℝ B (cyl (b*r) t (k*z))) (basisVector 2)).mulVec (tubeAngularUnit t))))*pk

end
end Ericksen.Plane.Dilation
