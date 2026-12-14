import Ericksen.DenseAxisParameters

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Cartesian coordinates with the transverse axes turned through a fixed
angle. The positive first coordinate defines an open angular half-space. -/
def transverseFrame (m : ℝ) (x : V) : V :=
  ![Real.cos m*x 0+Real.sin m*x 1,-Real.sin m*x 0+Real.cos m*x 1,x 2]

/-- Radius, lifted angle, and height in the transverse half-space. -/
def halfspaceReading (m : ℝ) (x : V) : V :=
  let v:=axisComplex (transverseFrame m x)
  ![‖v‖,m+v.arg,x 2]

/-- Turning the axes subtracts the frame angle from the polar coordinate.
Turning back recovers the Cartesian point, including points on the axis. -/
theorem transverse_frame_return (m : ℝ) :
    (∀ r θ z,transverseFrame m (cyl r θ z)=cyl r (θ-m) z) ∧
    (∀ x:V,transverseFrame (-m) (transverseFrame m x)=x) := by
  constructor
  · intro r θ z;ext i;fin_cases i <;> simp [transverseFrame,cyl,Real.cos_sub,Real.sin_sub] <;> ring
  · intro x;ext i;fin_cases i <;> simp [transverseFrame] <;>
      first | linear_combination x 0*(Real.sin_sq_add_cos_sq m) | linear_combination x 1*(Real.sin_sq_add_cos_sq m)

/-- The lifted polar chart reconstructs all Cartesian points. For positive
radius it also recovers every parameter with angle in the open band of width
two pi about the chosen frame. -/
theorem halfspace_reading_inverse (m : ℝ) :
    (∀ x:V,F3.source (halfspaceReading m x)=x) ∧
    ∀ t:V,0<t 0 → t 1-m∈Ioo (-Real.pi) Real.pi →
      halfspaceReading m (F3.source t)=t := by
  constructor
  · intro x
    let y:=transverseFrame m x
    have eq:=congrArg (transverseFrame (-m)) (axis_polar_readings.1 y)
    rw [(transverse_frame_return _).1,show transverseFrame (-m) y=x from (transverse_frame_return m).2 x] at eq
    change cyl _ (m+(axisComplex y).arg) (x 2)=x
    simpa only [sub_neg_eq_add,add_comm (axisComplex y).arg m] using eq
  · intro t pt band
    let v:V:=![t 0,t 1-m,t 2]
    have rot : transverseFrame m (F3.source t)=F3.source v:=(transverse_frame_return m).1 _ _ _
    obtain ⟨r,a⟩:=axis_polar_readings.2 v pt band
    ext i;fin_cases i
    · change ‖axisComplex (transverseFrame m (F3.source t))‖=t 0;rw [rot,r];rfl
    · change m+(axisComplex (transverseFrame m (F3.source t))).arg=t 1;rw [rot,a];change m+(t 1-m)=t 1;ring
    · rfl

/-- The angular half-space is convex, and its lifted polar coordinates
are continuous there. The radial coordinate is strictly positive on it. -/
theorem halfspace_reading_chart (m : ℝ) :
    let H:= {x:V | 0<transverseFrame m x 0}
    Convex ℝ H ∧ ContinuousOn (halfspaceReading m) H ∧ ∀ x∈H,0<halfspaceReading m x 0 := by
  intro H
  let Z (x:V):=axisComplex (transverseFrame m x)
  have cz : Continuous Z:=by
    have eq : Z=fun x:V=>((transverseFrame m x 0):ℂ)+(transverseFrame m x 1:ℂ)*Complex.I:=by
      funext x;apply Complex.ext <;> simp [Z,axisComplex]
    rw [eq];dsimp [transverseFrame];fun_prop
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    change 0<Real.cos m*x 0+Real.sin m*x 1 at hx
    change 0<Real.cos m*y 0+Real.sin m*y 1 at hy
    change 0<Real.cos m*(a*x 0+b*y 0)+Real.sin m*(a*x 1+b*y 1)
    have pos : 0<a*(Real.cos m*x 0+Real.sin m*x 1)+b*(Real.cos m*y 0+Real.sin m*y 1):=by
      rcases ha.eq_or_lt with rfl|p
      · simpa [show b=1 by linarith] using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos p hx) (mul_nonneg hb hy.le)
    linarith only [pos]
  · intro x hx
    have slit : Z x∈Complex.slitPlane:=Or.inl hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr;intro i;fin_cases i
    · exact cz.norm.continuousAt
    · exact continuousAt_const.add ((Complex.continuousAt_arg slit).comp cz.continuousAt)
    · exact (continuous_apply 2).continuousAt
  · intro x hx;apply norm_pos_iff.mpr
    intro eq;have re:=congrArg Complex.re eq;change transverseFrame m x 0=0 at re
    exact (ne_of_gt hx) re
end
end Ericksen.Variable
