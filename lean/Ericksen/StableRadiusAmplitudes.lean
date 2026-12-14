import Ericksen.StableRadialQuadratic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Equations in positive radius, with time equal to the logarithm of radius. -/
def stableRadiusLaws (Q : X →L[ℝ] X →L[ℝ] Y) (x : ℝ → X) (v : ℝ → Y) (r : ℝ) : Prop :=
  HasDerivAt x (r⁻¹ • (-x r)) r ∧ HasDerivAt v (r⁻¹ • ((-2:ℝ) • v r+Q (x r) (x r))) r

def slowAmplitude (x : ℝ → X) (r : ℝ) := r • x r
def fastAmplitude (Q : X →L[ℝ] X →L[ℝ] Y) (x : ℝ → X) (v : ℝ → Y) (r : ℝ) :=
  r^2 • v r-Real.log r • Q (slowAmplitude x r) (slowAmplitude x r)

theorem radius_invariant_derivatives (Q : X →L[ℝ] X →L[ℝ] Y) {x : ℝ → X} {v : ℝ → Y}
    {r : ℝ} (pos : 0<r) (h : stableRadiusLaws Q x v r) :
    HasDerivAt (slowAmplitude x) 0 r ∧ HasDerivAt (fastAmplitude Q x v) 0 r := by
  have hx : HasDerivAt (slowAmplitude x) 0 r := by
    convert (hasDerivAt_id r).smul h.1 using 1
    simp [smul_smul,pos.ne']
  refine ⟨hx,?_⟩
  have hQ : HasDerivAt (fun t => Q (slowAmplitude x t) (slowAmplitude x t)) 0 r := by
    have f := (Q.hasFDerivAt_of_bilinear hx.hasFDerivAt hx.hasFDerivAt).hasDerivAt
    simpa using f
  convert (((hasDerivAt_id r).pow 2).smul h.2).sub ((Real.hasDerivAt_log pos.ne').smul hQ) using 1
  simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one,smul_zero,zero_add,
    slowAmplitude,map_smul,ContinuousLinearMap.smul_apply,smul_add,smul_smul]
  rw [show r^2 * (r⁻¹ * -2)= -(2*r) by field_simp; ring,
      show r^2*r⁻¹=r by field_simp; ring,
      show r⁻¹*(r*r)=r by field_simp]
  module

theorem radius_amplitudes_reconstruct (Q : X →L[ℝ] X →L[ℝ] Y) (x : ℝ → X) (v : ℝ → Y)
    {r : ℝ} (hr : r≠0) :
    x r=r⁻¹ • slowAmplitude x r ∧
    v r=(r^2)⁻¹ • (fastAmplitude Q x v r+Real.log r • Q (slowAmplitude x r) (slowAmplitude x r)) := by
  simp [slowAmplitude,fastAmplitude,smul_smul,hr]

/-- One pair of amplitudes works at every radius in the given connected open interval.
This applies directly to exterior half-rays as well as bounded intervals. -/
theorem stable_radius_representation (Q : X →L[ℝ] X →L[ℝ] Y) {s : Set ℝ} (op : IsOpen s)
    (conn : IsPreconnected s) (positive : ∀ r∈s,0<r) {r₀ : ℝ} (base : r₀∈s)
    {x : ℝ → X} {v : ℝ → Y} (laws : ∀ r∈s,stableRadiusLaws Q x v r) :
    ∃! p : X×Y, ∀ r∈s, x r=r⁻¹ • p.1 ∧ v r=(r^2)⁻¹ • (p.2+Real.log r • Q p.1 p.1) := by
  have h r hr := radius_invariant_derivatives Q (positive r hr) (laws r hr)
  have slow {r} (hr : r∈s) : slowAmplitude x r=slowAmplitude x r₀ :=
    op.is_const_of_deriv_eq_zero conn (fun t ht => (h t ht).1.differentiableAt.differentiableWithinAt)
      (fun t ht => (h t ht).1.deriv) hr base
  have fast {r} (hr : r∈s) : fastAmplitude Q x v r=fastAmplitude Q x v r₀ :=
    op.is_const_of_deriv_eq_zero conn (fun t ht => (h t ht).2.differentiableAt.differentiableWithinAt)
      (fun t ht => (h t ht).2.deriv) hr base
  refine ⟨(slowAmplitude x r₀,fastAmplitude Q x v r₀),?_,?_⟩
  · intro r hr
    simpa only [slow hr,fast hr] using radius_amplitudes_reconstruct Q x v (positive r hr).ne'
  · rintro ⟨a,b⟩ hp
    obtain ⟨xa,vb⟩ := hp r₀ base
    have nz := (positive r₀ base).ne'
    have ax : slowAmplitude x r₀=a := by simp [slowAmplitude,xa,smul_smul,nz]
    apply Prod.ext ax.symm
    simp [fastAmplitude,ax,vb,smul_smul,nz]

/-- Every choice of the two constant amplitudes yields a solution for positive radii. -/
theorem stable_radius_formula_solves (Q : X →L[ℝ] X →L[ℝ] Y) (a : X) (b : Y) {r : ℝ} (hr : 0<r) :
    stableRadiusLaws Q (fun t => t⁻¹ • a) (fun t => (t^2)⁻¹ • (b+Real.log t • Q a a)) r := by
  constructor
  · convert ((hasDerivAt_id r).inv hr.ne').smul_const a using 1
    simp [smul_smul,← neg_smul,← inv_pow, pow_two]
    congr 1; field_simp
  · have den := ((hasDerivAt_id r).pow 2).inv (pow_ne_zero 2 hr.ne')
    have num := (hasDerivAt_const r b).add ((Real.hasDerivAt_log hr.ne').smul_const (Q a a))
    convert den.smul num using 1
    simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one,zero_add,map_smul,ContinuousLinearMap.smul_apply,
      smul_add,smul_smul]
    rw [show -(2*r)/(r^2)^2 = r⁻¹*(-2*(r^2)⁻¹) by field_simp; ring]
    module
end
end Ericksen.Plane.CylinderModes
