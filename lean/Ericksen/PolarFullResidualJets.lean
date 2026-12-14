import Ericksen.PolarPhaseTestLines

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- On both polar caps the axial velocity along a horizontal test line
equals the constant signed height of that line. -/
theorem pole_line_axial_velocity {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (z : PoleTestSite e s) (t : ℝ) :
    poleLineVelocity g 2 z t=Real.cos z.1.val.val.val.1 := by
  rw [poleLineVelocity,pole_posed_velocity _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero)]
  change poleTestLine z t 2=_
  rcases z with ⟨v,j⟩;fin_cases j <;> simp [poleTestLine,tubeLogPosition,poleUnitLabel,cyl,basisVector]

/-- The velocity annihilates the energy-weighted phase. This is a
pointwise algebraic identity at every nonzero source velocity. -/
theorem pole_gram_residual_horizontal (C : Mat) (v : V) (nv : v≠0) :
    let Q:=dot v (C.mulVec v)
    let R:=Q/dot v v
    dot v (C.mulVec v-R • v)=0 := by
  intro Q R
  change dotProduct v (_-R • v)=0
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  change Q-Q/dot v v*dot v v=0
  have den : dot v v≠0:=fun h=>nv (dotProduct_self_eq_zero.mp h)
  rw [div_mul_cancel₀ _ den,sub_self]

/-- The complete physical strain residual has a radius-sized value and
bounded unscaled derivative in both horizontal Cartesian directions.
The axial component is recovered using the nonzero signed height. -/
theorem pole_full_residual_line_jets {d c q U spinRate S e s} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (thin : s≤1/2)
    (phase : ∀ a : Fin 2,PoleLineJet poleTestRadius poleTestRadius (poleLinePhase (e:=e) (s:=s) g a)) :
    ∀ a : Fin 3,PoleLineJet poleTestRadius poleTestRadius (poleLineResidual (e:=e) (s:=s) g a) := by
  have target:=(pole_energy_line_jets (e:=e) pos inj g H thin).1
  have trans (a : Fin 2) : PoleLineJet poleTestRadius poleTestRadius (poleLineResidual (e:=e) (s:=s) g a.castSucc):=by
    apply pole_line_jet_congr (pole_line_jet_mul_small target (phase a));intro z
    let y:=poleUnitLabel z.1.val.val
    let f:=poleTestFrame g z
    have loc : Tendsto (poleTestLine z) (𝓝 0) (𝓝 f.chart.base.coords):=by rw [show f.chart.base.coords=_ from g.mark y];exact pole_test_line_tendsto z
    have matched:=developed_frame_match g H.source H.target H.ort H.det H.spin H.physical y
    filter_upwards [loc.eventually matched,loc.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with t push mem
    exact (pole_metric_phase_residual (placed f.chart) _ _ _ ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds mem)).differentiableAt (by simp)) push a).symm
  have vel (a):=pole_regular_to_scaled (@pole_test_radii e s) (pole_velocity_line_jet g H a)
  have h (z : PoleTestSite e s) : 1/2≤|poleLineVelocity g 2 z 0|:=by
    rw [pole_line_axial_velocity g H];exact pole_half_cap_height _ (z.1.property.trans thin)
  have inv:=pole_line_jet_inv (vel 2) (by norm_num : (0:ℝ)<1/2) h
  have first:=pole_line_jet_mul_small (vel 0) (trans 0)
  have second:=pole_line_jet_mul_small (vel 1) (trans 1)
  intro a;fin_cases a
  · exact trans 0
  · exact trans 1
  · apply pole_line_jet_congr (pole_line_jet_mul_small inv (pole_line_jet_neg (pole_line_jet_add first second)))
    intro z;apply Eventually.of_forall;intro t
    let v:=fun k=>poleLineVelocity g k z t
    let b:=fun k=>poleLineResidual g k z t
    have nz : v 2≠0:=by
      dsimp only [v];rw [pole_line_axial_velocity g H];exact abs_pos.mp ((by norm_num : (0:ℝ)<1/2).trans_le (pole_half_cap_height _ (z.1.property.trans thin)))
    have eq:=pole_gram_residual_horizontal (poleLineGram g z t) v (fun h=>nz (congrFun h 2))
    change dot v b=0 at eq
    change (v 2)⁻¹* -(v 0*b 0+v 1*b 1)=b 2
    rw [inv_mul_eq_iff_eq_mul₀ nz]
    simp only [dot,dotProduct,Fin.sum_univ_three] at eq
    linarith only [eq]

end
end Ericksen.Plane.Dilation
