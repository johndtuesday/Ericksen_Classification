import Ericksen.ContinuedCircleReadings
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Frame Phase

/-- Arclength parametrization in the first two axes of a Cartesian basis. It is
physical arclength when those axes are the radial and axial unit vectors. -/
def meridianParam (e : V ≃L[ℝ] V) (R : ℝ) (o : V) :=
  meridianCircle o (e (basisVector 0)) (e (basisVector 1)) R 0

/-- Real and imaginary parts give the two physical meridian displacements. -/
theorem planeEmbed_components (e : V ≃L[ℝ] V) (z : ℂ) :
    planeEmbed e z=z.re • e (basisVector 0)+z.im • e (basisVector 1) := by
  unfold planeEmbed; rw [←map_smul,←map_smul,←map_add]; apply congrArg e
  funext i; fin_cases i <;> simp [basisVector]

/-- The arclength parametrization covers exactly the translated center circle,
is continuous and repeats after one circumference. -/
theorem meridian_param_circle (e : V ≃L[ℝ] V) {R : ℝ} (pr : 0<R) (o : V) :
    range (meridianParam e R o)=meridianCenters e R o ∧ Continuous (meridianParam e R o) ∧
    Function.Periodic (meridianParam e R o) (2*Real.pi*R) := by
  have val (t) : meridianParam e R o t=o+(R*Real.cos (t/R)) • e (basisVector 0)+(R*Real.sin (t/R)) • e (basisVector 1) := by
    simp [meridianParam,meridianCircle]
  refine ⟨?_,?_,?_⟩
  · ext y; constructor
    · rintro ⟨t,rfl⟩
      let z : ℂ := ⟨R*Real.cos (t/R),R*Real.sin (t/R)⟩
      refine ⟨z,?_,?_⟩
      · rw [mem_sphere,dist_zero_right]
        have h := Complex.sq_norm z
        simp only [Complex.normSq_apply, z] at h
        nlinarith [Real.sin_sq_add_cos_sq (t/R),norm_nonneg z,
          show (R*Real.cos (t/R))^2+(R*Real.sin (t/R))^2=R^2 by
            rw [mul_pow,mul_pow,←mul_add,add_comm,Real.sin_sq_add_cos_sq,mul_one]]
      · rw [planeEmbed_components,val]; abel
    · rintro ⟨z,hz,eq⟩
      rw [mem_sphere,dist_zero_right] at hz
      refine ⟨z.arg*R,?_⟩
      have re := Complex.norm_mul_cos_arg z
      have im := Complex.norm_mul_sin_arg z
      rw [hz] at re im
      rw [val,mul_div_cancel_right₀ _ pr.ne',re,im,add_assoc,←planeEmbed_components,eq]; abel
  · unfold meridianParam meridianCircle; fun_prop
  · intro x; rw [val,val,show (x+2*Real.pi*R)/R=x/R+2*Real.pi by field_simp,
      Real.cos_add_two_pi,Real.sin_add_two_pi]

/-- Alignment of the two meridian basis vectors identifies a parameter shift
with the full original marked circle in the actual target ruler. -/
theorem meridian_param_marked {c : CircleGeometry} {e : V ≃L[ℝ] V} {o : V}
    (axis : unitDirection c.target.spin=e (basisVector 1))
    (radial : ∀ y∈meridianCenters e c.radius o,meridianRadial c.target c.axisPoint y=e (basisVector 0))
    (x : ℝ) :
    (fun h => meridianParam e c.radius o (x+h)) =
      markedMeridianCircle c.target c.axisPoint (meridianParam e c.radius o x) c.radius (x/c.radius) := by
  have mem : meridianParam e c.radius o x∈meridianCenters e c.radius o :=
    (meridian_param_circle e c.radius_pos o).1 ▸ mem_range_self x
  funext h; dsimp only [markedMeridianCircle]; rw [radial _ mem,axis]
  simp only [meridianParam,meridianCircle,zero_add,add_div]
  abel

end
end Ericksen.Plane
