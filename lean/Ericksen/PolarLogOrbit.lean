import Ericksen.PolarLiftedLineMoment
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Finite similarity time on the actual lifted labels, including height. -/
def poleLiftOrbit (w : ℝ) (x : V) (t : ℝ) : V := ![x 0+t,x 1+w*t,Real.exp t*x 2]

/-- Each lifted ray is continuous through every finite time. -/
theorem pole_lift_orbit_continuous (w : ℝ) (x : V) : Continuous (poleLiftOrbit w x) := by
  apply continuous_pi;intro a;fin_cases a <;> simp [poleLiftOrbit] <;> fun_prop

/-- At time zero the unwrapped point is recovered including its azimuth. -/
theorem pole_lift_orbit_zero (w : ℝ) (x : V) : poleLiftOrbit w x 0=x := by
  ext a;fin_cases a <;> simp [poleLiftOrbit]

/-- The Cartesian velocity of this lifted path is the spin-dilation field. -/
theorem pole_lift_orbit_velocity (w : ℝ) (x : V) (t : ℝ) :
    let X := tubeLogPosition (poleLiftOrbit w x t)
    HasDerivAt (fun s => tubeLogPosition (poleLiftOrbit w x s)) ![X 0-w*X 1,X 1+w*X 0,X 2] t := by
  intro X
  have r := ((hasDerivAt_id t).const_add (x 0)).exp
  have a := ((hasDerivAt_id t).const_mul w).const_add (x 1)
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · convert r.mul a.cos using 1; simp [X,poleLiftOrbit,tubeLogPosition,cyl]; ring
  · convert r.mul a.sin using 1; simp [X,poleLiftOrbit,tubeLogPosition,cyl]; ring
  · exact (Real.hasDerivAt_exp t).mul_const (x 2)

/-- Undoing spin gives a stationary complex horizontal reading along a
differentiable director curve with the physical angular velocity. -/
theorem pole_derotated_horizontal_deriv {A : ℝ → V} (w θ t : ℝ)
    (ha : HasDerivAt A ![-w*A t 1,w*A t 0,0] t) :
    HasDerivAt (fun s => poleUndoSpin (θ+w*s)*poleHorizontalNumber (A s)) 0 t := by
  have angle := (((hasDerivAt_id t).const_mul w).const_add θ).ofReal_comp
  have fac := (angle.const_mul (-Complex.I)).cexp
  have num := ((hasDerivAt_pi.mp ha 0).ofReal_comp).add (((hasDerivAt_pi.mp ha 1).ofReal_comp).const_mul Complex.I)
  convert fac.mul num using 1
  simp [Complex.ofReal_mul];ring_nf;simp [Complex.I_sq]

/-- The coherent squared moment has zero derivative at every similarity
time, including a point where a horizontal projection vanishes. -/
theorem pole_lifted_moment_deriv {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (j : Fin 3) (x : V) (t : ℝ) : HasDerivAt (fun s => poleLiftedMoment g j (poleLiftOrbit w x s)) 0 t := by
  let a := poleLiftOrbit w x t
  let X := tubeLogPosition a
  let f := g.frame a
  let A := poleDirector f j
  let Y := polarRulerGenerator c.material U
  have cen := H.source ▸ c.source_zero
  have cy : Y.field 0=0 := by
    rw [pole_posed_velocity _ _ H.ort H.det _ H.spin cen];ext k;fin_cases k <;> simp
  have field := pole_signed_orbit_derivative pos inj f Y c.spatial 0 q cy H.target
    (developed_frame_match g H.source H.target H.ort H.det H.spin H.physical a) j
  have mark : f.chart.base.coords=X := g.mark a
  dsimp only at field
  rw [mark,pole_posed_director_spin H.ort H.det H.spin cen] at field
  have reg := pole_director_two pos inj f j
  rw [mark] at reg
  have vel := pole_lift_orbit_velocity w x t
  change HasDerivAt _ ![X 0-w*X 1,X 1+w*X 0,X 2] t at vel
  rw [←pole_posed_velocity _ _ H.ort H.det _ H.spin cen X] at vel
  have der := (reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t vel
  rw [field] at der
  have stationary := pole_derotated_horizontal_deriv (A:=fun s => A (tubeLogPosition (poleLiftOrbit w x s))) w (x 1) t der
  have zero := stationary.mul stationary
  simp only [zero_mul,mul_zero,add_zero,←pow_two] at zero
  apply zero.congr_of_eventuallyEq
  filter_upwards [(pole_lift_orbit_continuous w x).continuousAt.tendsto.eventually (pole_developed_square_germ g pos inj j a)] with s eq
  change (_ * _)^2=(_ * _)^2
  rw [mul_pow,mul_pow];exact congrArg (_ * ·) eq

/-- The physical cylindrical line angle is invariant for every finite
similarity time on the lifted development, with no sign or winding choice. -/
theorem pole_lifted_angle_orbit {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (j : Fin 3) (x : V) (t : ℝ) : poleLiftedAngle g j (poleLiftOrbit w x t)=poleLiftedAngle g j x := by
  have d := pole_lifted_moment_deriv g pos inj H j x
  have eq := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simp only [pole_lift_orbit_zero] at eq
  unfold poleLiftedAngle;rw [eq]

/-- Translation induced on the log plane by a fixed similarity time. -/
def poleLogShift (w t : ℝ) : P := ![t,w*t]

/-- The whole fixed-height angle function translates between the two
unwrapped planes. The same time works throughout a differentiating neighborhood. -/
theorem pole_fixed_angle_translate {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (j : Fin 3) (h t : ℝ) : poleFixedAngle g h j = fun p => poleFixedAngle g (Real.exp t*h) j (p+poleLogShift w t) := by
  funext p;rw [pole_fixed_is_lifted,pole_fixed_is_lifted]
  exact (pole_lifted_angle_orbit g pos inj H j ![p 0,p 1,h] t).symm
end
end Ericksen.Plane.Dilation
