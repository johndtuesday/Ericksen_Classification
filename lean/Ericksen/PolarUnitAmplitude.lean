import Ericksen.PolarShellTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The unit-shell reading uses the Euclidean transverse amplitude at the
actual lifted point of the specified development. -/
def poleShellReading {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (z : shellStrip) : ℝ :=
  polePlaneAmplitude (poleDevelopedCartesian g (poleUnitLabel z))

/-- The metric time form is bounded by the size of the tested displacement
divided by physical speed, with the fixed three-coordinate norm comparison. -/
theorem pole_time_bound (v w : V) (speed : 0<readingLength v) :
    |poleVelocityForm v w|≤3*‖w‖/readingLength v := by
  have sq : (readingLength v)^2=dot v v:=Real.sq_sqrt (Finset.sum_nonneg fun i _=>mul_self_nonneg (v i))
  have pos : 0<dot v v:=sq ▸ sq_pos_of_pos speed
  rw [pole_velocity_form_apply,abs_div,abs_of_pos pos,←sq]
  apply (div_le_div_iff₀ (sq_pos_of_pos speed) speed).mpr
  have bd:=(material_abs_dot_bound v w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sup_norm_le_readingLength v) (by norm_num : 0≤(3:ℝ))) (norm_nonneg w))
  nlinarith only [mul_le_mul_of_nonneg_right bd speed.le]

/-- At a physical chart with a matched pair and unit lower source speed,
every transverse phase amplitude is bounded by one constant from the positive
spectrum alone. The chart and both rotation rates may vary. -/
theorem pole_marked_amplitude_bound {d : V} (pos : ∀ i,0<d i) :
    ∃ C : ℝ,0<C ∧ ∀ (f : BasedFrame d) (Y D : Generator 1),
    1≤readingLength (Y.field f.chart.base.coords) →
    fderiv ℝ (placed f.chart) f.chart.base.coords (Y.field f.chart.base.coords)=D.field f.point →
    polePlaneAmplitude (fun i=>poleCartesianPhase (placed f.chart) Y D f.chart.base.coords (basisVector i))≤C := by
  obtain ⟨K,pK,stretch⟩:=marked_forward_derivative_bound pos
  obtain ⟨k,pk,vel⟩:=proper_matched_speed_bounds d pos
  let B:=9*k*K+3
  have pB : 0<B:=by dsimp [B];positivity
  refine ⟨2*B,by positivity,?_⟩;intro f Y D floor law
  let u:=Y.field f.chart.base.coords
  let v:=D.field f.point
  let J:=fderiv ℝ (placed f.chart) f.chart.base.coords
  have a : 1≤3*k*readingLength v:=calc
    1 ≤ readingLength u:=floor
    _ ≤ 3*‖u‖:=physical_length_le_three_norm u
    _ ≤ 3*(k*‖v‖):=mul_le_mul_of_nonneg_left (vel f Y D law).2 (by norm_num)
    _ ≤ 3*k*readingLength v:=by rw [←mul_assoc];gcongr;exact sup_norm_le_readingLength v
  have pv : 0<readingLength v:=by by_contra! h;nlinarith only [a,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤3*k) h]
  let b:=fun i : Fin 2=>poleCartesianPhase (placed f.chart) Y D f.chart.base.coords (basisVector i)
  have each (i : Fin 2) : |b i|≤B:=by
    let w:=sliceMap (basisVector i)
    have cap : ‖w‖≤1:=by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j;fin_cases i <;> fin_cases j <;> norm_num [w,sliceMap,basisVector]
    have st : ‖J w‖≤K:=(stretch f w).trans (mul_le_of_le_one_right pK.le cap)
    have hi : |poleVelocityForm v (J w)|≤9*k*K:=by
      apply (pole_time_bound v (J w) pv).trans
      apply (div_le_iff₀ pv).mpr
      nlinarith only [mul_le_mul_of_nonneg_right a (by positivity : 0≤3*K),st]
    have pu : 0<readingLength u:=zero_lt_one.trans_le floor
    have lo : |poleVelocityForm u w|≤3:=by
      apply (pole_time_bound u w pu).trans
      apply (div_le_iff₀ pu).mpr;linarith
    change |poleVelocityForm v (J w)-poleVelocityForm u w|≤B
    exact (abs_sub _ _).trans (add_le_add hi lo)
  have sq (i : Fin 2) : (b i)^2≤B^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) pB.le).mpr (each i)
  change Real.sqrt ((b 0)^2+(b 1)^2)≤2*B
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith only [sq 0,sq 1,sq_nonneg B]⟩

/-- The bound for the unit shell is uniform over every physical developed
family of the given spectrum, including all lifted longitudes and both ends. -/
theorem pole_shell_uniform_bound {d : V} (pos : ∀ i,0<d i) :
    ∃ C : ℝ,0<C ∧ ∀ {c q U ω S} (g : DevelopedPolarFamily d c q U ω S),
    c.sourceCenter=0 → c.spatial.field q=0 → U.transpose*U=1 → U.det=1 →
    c.material.spin=ω • U.mulVec (basisVector 2) →
    (∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z)) →
    ∀ z,poleShellReading g z≤C := by
  obtain ⟨C,pC,bound⟩:=pole_marked_amplitude_bound pos
  refine ⟨C,pC,?_⟩;intro c q U ω S g sc cd ort det spin phys z
  let x:=poleUnitLabel z
  let Y:=polarRulerGenerator c.material U
  have iso (a : V) : readingLength (U.mulVec a)=readingLength a:=by
    unfold readingLength;congr 1
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,ort,one_mulVec]
  have floor : 1≤readingLength (Y.field (tubeLogPosition x)):=by
    rw [←iso,polar_ruler_generator_field _ U ort,pole_unit_material_point c sc U ort det ω spin]
    exact shell_velocity_length_floor c U ort zero_lt_one z
  have mat:= (developed_frame_match g sc cd ort det spin phys x).self_of_nhds
  have bd:=bound (g.frame x) Y c.spatial ((g.mark x).symm ▸ floor) mat
  rw [g.mark] at bd
  exact bd

end
end Ericksen.Plane.Dilation
