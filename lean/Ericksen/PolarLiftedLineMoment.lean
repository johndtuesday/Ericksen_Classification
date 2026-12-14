import Ericksen.PolarLogAngleOperator
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Complex Cartesian horizontal component of a vector in the source ruler. -/
def poleHorizontalNumber (v : V) : ℂ := (v 0:ℂ)+Complex.I*(v 1:ℂ)

/-- Undo the ordinary rotation of one horizontal vector by its lifted azimuth. -/
def poleUndoSpin (θ : ℝ) := Complex.exp (-Complex.I*(θ:ℂ))

/-- The de-rotation has unit modulus at every real azimuth. -/
theorem pole_undo_spin_norm (θ : ℝ) : ‖poleUndoSpin θ‖=1 := by simp [poleUndoSpin,Complex.norm_exp,Complex.mul_re]

/-- Its square is the angular factor for an unoriented horizontal line. -/
theorem pole_undo_spin_sq (p : P) : (poleUndoSpin (p 1))^2=poleLogFactor 0 (-2) p := by
  rw [pow_two,poleUndoSpin,←Complex.exp_add,poleLogFactor];congr 1;push_cast;ring

/-- The norm of the complex square is the squared physical horizontal length. -/
theorem pole_horizontal_square_norm (v : V) : ‖poleHorizontalNumber v ^ 2‖=horizontalLengthSq v := by
  rw [norm_pow,Complex.sq_norm]
  simp [poleHorizontalNumber,horizontalLengthSq,Complex.normSq_apply,pow_two]

/-- Normalizing the de-rotated square gives the cylindrical line angle, with
the same totalized value at a vanishing horizontal projection. -/
theorem pole_normalize_moment (θ : ℝ) (A : V → V) (x : V) :
    let M := (poleUndoSpin θ*poleHorizontalNumber (A x))^2
    M/(‖M‖:ℂ)=(poleUndoSpin θ)^2*horizontalLineAngle A x := by
  intro M
  have norm : ‖M‖=horizontalLengthSq (A x) := by
    simp only [M,mul_pow,norm_mul,norm_pow,pole_undo_spin_norm,one_pow,one_mul]
    exact (by simpa only [norm_pow] using pole_horizontal_square_norm (A x))
  rw [norm];simp only [M,mul_pow,horizontalLineAngle,poleHorizontalNumber];ring

/-- Equality of the two physical director dyads determines the complex
squared horizontal component, even when the signed vectors differ. -/
theorem pole_square_of_dyad {a b : V} (eq : vecMulVec a a=vecMulVec b b) :
    poleHorizontalNumber a^2=poleHorizontalNumber b^2 := by
  have h (i j : Fin 3) : (a i:ℂ)*(a j:ℂ)=(b i:ℂ)*(b j:ℂ) := by
    exact_mod_cast (congrArg (fun M : Mat => M i j) eq : a i*a j=b i*b j)
  unfold poleHorizontalNumber
  linear_combination h 0 0 + (2*Complex.I)*h 0 1 + Complex.I^2*h 1 1

/-- At each lifted point, the whole neighboring family gives the same
squared horizontal vector as the single based physical germ. No globally
continuous signs of principal directors are required. -/
theorem pole_developed_square_germ {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) (x : V) :
    ∀ᶠ y in 𝓝 x,
      poleHorizontalNumber (poleDirector (g.frame y) j (tubeLogPosition y))^2 =
      poleHorizontalNumber (poleDirector (g.frame x) j (tubeLogPosition y))^2 := by
  have fixed := pole_director_germ pos inj (g.frame x)
  rw [g.mark] at fixed
  filter_upwards [g.coherent x,tube_log_position_smooth.continuous.continuousAt.tendsto.eventually fixed] with y same fg
  have moving := (pole_director_germ pos inj (g.frame y)).self_of_nhds.2 j
  rw [g.mark] at moving
  exact pole_square_of_dyad (moving.symm.trans (((material_projector_force_germ d j same).1.self_of_nhds).trans (fg.2 j)))

/-- The sign-independent, unnormalized rotating horizontal moment of the
principal line on the full, three-dimensional lifted development. -/
def poleLiftedMoment {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (j : Fin 3) (x : V) :=
  (poleUndoSpin (x 1)*poleHorizontalNumber (poleDirector (g.frame x) j (tubeLogPosition x)))^2

/-- The cylindrical unit-line reading wherever its horizontal projection is nonzero. -/
def poleLiftedAngle {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (j : Fin 3) (x : V) :=
  let M := poleLiftedMoment g j x
  M/(‖M‖:ℂ)

/-- On any fixed-height plane the developed angle agrees on a neighborhood
with the twice-rotating physical angle in one chart based at the given mark. -/
theorem pole_height_angle_germ {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) (h : ℝ) (p : P) :
    let f := g.frame ![p 0,p 1,h]
    (fun y : P => poleLiftedAngle g j ![y 0,y 1,h]) =ᶠ[𝓝 p]
      fun y => poleLogFactor 0 (-2) y * horizontalLineAngle (poleDirector f j) (poleHeightMap h y) := by
  intro f
  let lab (y : P) : V := ![y 0,y 1,h]
  have ct : Continuous lab := continuous_pi fun a => by fin_cases a <;> first | exact continuous_apply _ | exact continuous_const
  filter_upwards [ct.continuousAt.tendsto.eventually (pole_developed_square_germ g pos inj j (lab p))] with y eq
  let m := (poleUndoSpin (y 1)*poleHorizontalNumber (poleDirector f j (poleHeightMap h y)))^2
  have num : poleLiftedMoment g j (lab y)=m := by
    change (_ * _)^2=(_ * _)^2
    rw [mul_pow,mul_pow,pole_height_position];exact congrArg ((poleUndoSpin (y 1))^2 * ·) eq
  change poleLiftedMoment g j (lab y)/(‖poleLiftedMoment g j (lab y)‖:ℂ)=_
  rw [num,←pole_undo_spin_sq];exact pole_normalize_moment _ _ _

/-- Fixed-height developed angle with the chart's actual base point, exactly
in the conventions of the log-plane checkpoint. -/
def poleFixedAngle {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (h : ℝ) (j : Fin 3) (p : P) :=
  let f := g.frame ![p 0,p 1,h]
  Complex.exp (-2*Complex.I*(p 1:ℂ))*horizontalLineAngle (poleDirector f j) f.chart.base.coords

/-- Normalization of the coherent moment recovers the fixed-height angle
at every mark without a sign choice or a global angle branch. -/
theorem pole_fixed_is_lifted {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (h : ℝ) (j : Fin 3) (p : P) : poleFixedAngle g h j p=poleLiftedAngle g j ![p 0,p 1,h] := by
  simp only [poleFixedAngle,g.mark,poleLiftedAngle,poleLiftedMoment]
  rw [pole_normalize_moment]
  congr 1
  change _=(poleUndoSpin (p 1))^2
  rw [pole_undo_spin_sq,poleLogFactor];congr 1;push_cast;ring
end
end Ericksen.Plane.Dilation
