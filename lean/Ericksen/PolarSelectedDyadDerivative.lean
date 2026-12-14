import Ericksen.PolarComplementaryLineReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- A uniform lower bound for the dyadic reconstruction denominator at all marks
on a small cap. The choice of cap is independent of lifted longitude. -/
theorem pole_selected_velocity_floor {d c q U spinRate S e s t δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (L : PoleIsolatedLabel g e i s δ B) (ts : t≤s) (narrow : B*t≤1/12) (z : PoleTestSite e t) :
    (1:ℝ)/36≤∑ a,poleLineVelocity g a z 0*poleLineProjected g i a z 0 := by
  let f:=poleTestFrame g z
  let v:=(poleShellSpeeds g z.1.val.val).1
  let A:=materialColumns f f.point
  have thick:=z.1.property.trans ts
  have axis : 1/2≤|v 2|:=by rw [show v 2=_ from (pole_shell_velocity_components g H _).1];exact pole_half_cap_height _ (thick.trans L.small)
  obtain ⟨k,big⟩:=pole_velocity_large_reading (marked_director_grams f pos inj).1 v
  have choose : k=i:=by
    by_contra other
    have bd:=L.readings z.1.val thick k other
    have ub:=(mul_le_mul_of_nonneg_left z.1.property L.bound).trans narrow
    change |dotProduct v (A k)|≤_ at bd
    change |v 2|≤3*|dotProduct v (A k)| at big
    linarith only [big,axis,bd,ub]
  subst k
  have amp : 1/6≤|dotProduct v (A i)|:=by change |v 2|≤3*|dotProduct v (A i)| at big;linarith only [axis,big]
  have eqv : (fun a=>poleLineVelocity g a z 0)=v:=by ext a;simp [v,poleLineVelocity,poleShellSpeeds,poleTestLine]
  change _≤dot (fun a=>poleLineVelocity g a z 0)
    ((materialProjectorStress d (placed f.chart) i (poleTestLine z 0)).mulVec (fun a=>poleLineVelocity g a z 0))
  rw [eqv,show poleTestLine z 0=f.chart.base.coords by simp [f,poleTestFrame,poleTestLine,g.mark],
    material_projector_at_mark f pos inj,rank_one_component]
  change _≤dotProduct (A i) v*dotProduct (A i) v
  rw [dotProduct_comm (A i)]
  nlinarith only [(sq_le_sq₀ (by norm_num : (0:ℝ)≤1/6) (abs_nonneg _)).mpr amp,sq_abs (dotProduct v (A i))]

/-- At one common positive cap width all entries of the original selected
projector have bounded ordinary horizontal first jets, for every sheet and both directions. -/
theorem pole_selected_dyad_line_jets {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) : ∃ t : ℝ,0<t ∧ t≤s ∧
      ∀ a b : Fin 3,PoleLineJet 1 1 (poleLineProjector (e:=e) (s:=t) g i a b) := by
  obtain ⟨η,pη,phase⟩:=pole_horizontal_phase_line_jets g E
  let t:=min s (min η (1/(12*(B+1))))
  have den : 0<12*(B+1):=by linarith only [L.bound]
  have pt : 0<t:=lt_min L.width (lt_min pη (one_div_pos.mpr den))
  have ts : t≤s:=min_le_left .. 
  have tiny : t≤1/(12*(B+1)):=(min_le_right ..).trans (min_le_right ..)
  have narrow : B*t≤1/12:=by nlinarith only [(le_div_iff₀ den).mp tiny,pt]
  have p:=phase t ((min_le_right ..).trans (min_le_left ..))
  have proj:=pole_chosen_line_velocity_jet pos inj g H L ts p
  have vel:=pole_velocity_line_jet (e:=e) (s:=t) g H
  have floor:=pole_selected_velocity_floor pos inj g H L ts narrow
  refine ⟨t,pt,ts,fun a b=>?_⟩
  apply pole_selected_stress_jet vel proj a b (by norm_num : (0:ℝ)<1/36) (fun z=>(floor z).trans (le_abs_self _))
  intro z
  let deno:=fun u=>∑ k,poleLineVelocity g k z u*poleLineProjected g i k z u
  have nz : deno 0≠0:=(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/36) (floor z)).ne'
  have ct (k) := ((vel k).regular z).continuousAt.mul ((proj k).regular z).continuousAt
  have cont : ContinuousAt deno 0:=by
    simpa only [deno,Fin.sum_univ_three] using ((ct 0).add (ct 1)).add (ct 2)
  have eq:=pole_material_spectral_germ (poleTestFrame g z) pos inj
  rw [show (poleTestFrame g z).chart.base.coords=_ from g.mark _] at eq
  filter_upwards [(pole_test_line_tendsto z).eventually eq,cont.eventually_ne nz] with u sp nu
  change poleLineProjector g i a b z u=poleLineProjected g i a z u*poleLineProjected g i b z u*(deno u)⁻¹
  rw [←div_eq_mul_inv,eq_div_iff nu]
  exact (sp.2.2 i (fun k=>poleLineVelocity g k z u)).2 a b

end
end Ericksen.Plane.Dilation
