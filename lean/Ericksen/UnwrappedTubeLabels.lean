import Ericksen.PolarSlabCoordinates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff

/-- Cartesian cylindrical position with logarithmic radius and unrestricted real
azimuth and height. All of ℝ³ is available as a convex coordinate domain. -/
def tubeLogPosition (x : V) : V := cyl (Real.exp (x 0)) (x 1) (x 2)

/-- Smoothness of the physical cylindrical position on the full lifted domain. -/
theorem tube_log_position_smooth : ContDiff ℝ ∞ tubeLogPosition := by
  have c (i : Fin 3) : ContDiff ℝ ∞ (fun x : V=>x i):=(ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff
  apply contDiff_pi.mpr;intro i;fin_cases i
  · exact (Real.contDiff_exp.comp (c 0)).mul (Real.contDiff_cos.comp (c 1))
  · exact (Real.contDiff_exp.comp (c 0)).mul (Real.contDiff_sin.comp (c 1))
  · exact c 2

/-- Spherical radius, similarity time and colatitude at a lifted physical cylinder point. -/
def tubeLogPolar (x : V) : V :=
  let R:=Real.sqrt (Real.exp (x 0)^2+(x 2)^2)
  ![R,Real.log R,Real.arccos (x 2/R)]

/-- The inverse labels are continuous everywhere on the lifted punctured cylinder;
the colatitude is strictly between its two poles. They recover the radius and the
signed axial height exactly, including on the equatorial plane. -/
theorem tube_log_polar_data :
    Continuous tubeLogPolar ∧ ∀ x,0<tubeLogPolar x 0 ∧ tubeLogPolar x 2∈Ioo 0 Real.pi ∧
      Real.exp (tubeLogPolar x 1)*Real.sin (tubeLogPolar x 2)=Real.exp (x 0) ∧
      Real.exp (tubeLogPolar x 1)*Real.cos (tubeLogPolar x 2)=x 2 := by
  let R:=fun x : V=>Real.sqrt (Real.exp (x 0)^2+(x 2)^2)
  have rp (x) : 0<R x:=Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.exp_pos _)) (sq_nonneg _))
  have ct : Continuous R:=by dsimp [R];fun_prop
  refine ⟨?_,?_⟩
  · apply continuous_pi;intro i;fin_cases i
    · exact ct
    · exact ct.log (fun x=>(rp x).ne')
    · exact Real.continuous_arccos.comp ((continuous_apply 2).div ct (fun x=>(rp x).ne'))
  · intro x
    let θ:=Real.arccos (x 2/R x)
    have sq : R x^2=Real.exp (x 0)^2+(x 2)^2:=Real.sq_sqrt (by positivity)
    have up : x 2/R x<1:=(div_lt_one (rp x)).mpr (by nlinarith [rp x,sq_pos_of_pos (Real.exp_pos (x 0))])
    have lo : -1<x 2/R x:=(lt_div_iff₀ (rp x)).mpr (by nlinarith [rp x,sq_pos_of_pos (Real.exp_pos (x 0))])
    have mem : θ∈Ioo 0 Real.pi:=⟨Real.arccos_pos.mpr up,(Real.arccos_le_pi _).lt_of_ne (fun eq=>not_le_of_gt lo (Real.arccos_eq_pi.mp eq))⟩
    have he : R x*Real.cos θ=x 2:=by rw [show Real.cos θ=x 2/R x from Real.cos_arccos lo.le up.le];field_simp
    have rad : R x*Real.sin θ=Real.exp (x 0):=by
      apply (sq_eq_sq₀ (mul_nonneg (rp x).le (Real.sin_pos_of_pos_of_lt_pi mem.1 mem.2).le) (Real.exp_pos _).le).mp
      have eq : (R x*Real.sin θ)^2+(R x*Real.cos θ)^2=R x^2:=by
        rw [mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,mul_one]
      rw [he,sq] at eq;linarith
    exact ⟨rp x,mem,by simpa only [show tubeLogPolar x 1=Real.log (R x) from rfl,Real.exp_log (rp x)] using rad,
      by simpa only [show tubeLogPolar x 1=Real.log (R x) from rfl,Real.exp_log (rp x)] using he⟩

/-- The continuous shell label subtracts the actual logarithmic rotation from the
unwrapped azimuth, retaining every winding number. -/
def tubeShellLabel (spinRate : ℝ) (x : V) : shellStrip :=
  ⟨(tubeLogPolar x 2,x 1-spinRate*tubeLogPolar x 1),⟨(tube_log_polar_data.2 x).2.1,mem_univ _⟩⟩

/-- In the spin-adapted ruler the log-cylinder position is exactly the finite-time
image of its canonical shell mark. -/
theorem tube_shell_parametrization (c : MaterialCircleBand) (src : c.sourceCenter=0)
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1) (spinRate : ℝ) (spin : c.material.spin=spinRate • U.mulVec (basisVector 2)) :
    Continuous (tubeShellLabel spinRate) ∧ ∀ x,
      properRay c.material 0 (materialShellMark c.sourceCenter U 1 (tubeShellLabel spinRate x)) (tubeLogPolar x 1)=
        U.mulVec (tubeLogPosition x) := by
  have coord (j : Fin 3) : Continuous (fun x=>tubeLogPolar x j):=(continuous_apply j).comp tube_log_polar_data.1
  refine ⟨((coord 2).prodMk ((continuous_apply 1).sub (continuous_const.mul (coord 1)))).subtype_mk _,?_⟩
  intro x
  obtain ⟨_,_,rad,height⟩:=tube_log_polar_data.2 x
  exact polar_slab_cartesian_mark c src U ort det spinRate spin _ _ _ _ _ rad height (by dsimp [tubeShellLabel];ring)

end
end Ericksen.Plane.Dilation
