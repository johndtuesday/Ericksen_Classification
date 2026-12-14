import Ericksen.RadialFrameTransport
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology

/-- The spatial part of the Cartesian derivative of a two-variable flow map. -/
def flowSpaceDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ × E → E) (t : ℝ) (x : E) : E →L[ℝ] E :=
  (fderiv ℝ P (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- Holding time fixed gives precisely the spatial derivative. -/
theorem flow_space_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ × E → E) (t : ℝ) (x : E) (reg : DifferentiableAt ℝ P (t,x)) :
    HasFDerivAt (fun y => P (t,y)) (flowSpaceDerivative P t x) x :=
  reg.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

/-- The actual spatial derivative solves the variational equation. The
time ODE is required on a spatial germ at this one time; the bracket is
not involved in interchanging the two derivatives. -/
theorem flow_space_variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ × E → E) (R : E → E) (t : ℝ) (x v : E) (reg : ContDiffAt ℝ 2 P (t,x))
    (field : DifferentiableAt ℝ R (P (t,x)))
    (ode : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => P (s,y)) (R (P (t,y))) t) :
    HasDerivAt (fun s => flowSpaceDerivative P s x v)
      (fderiv ℝ R (P (t,x)) (flowSpaceDerivative P t x v)) t := by
  let u : ℝ × E := (1,0)
  let w : ℝ × E := (0,v)
  let H := fderiv ℝ (fderiv ℝ P) (t,x)
  have dH := (reg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have evalD (z : ℝ × E) := dH.hasFDerivAt.clm_apply (hasFDerivAt_const z (t,x))
  have time (y : E) : HasDerivAt (fun s : ℝ => (s,y)) u t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have spatial : HasDerivAt (fun s : ℝ => (t,x+s • v)) w 0 := by
    have h := (hasDerivAt_const (0:ℝ) t).prodMk (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
    simpa [w] using h
  have near : ∀ᶠ y in 𝓝 x, fderiv ℝ P (t,y) u = R (P (t,y)) := by
    have smooth := (continuous_const.prodMk continuous_id : Continuous (fun y : E => (t,y))).continuousAt
      (reg.eventually (by norm_num))
    filter_upwards [ode,smooth] with y hy h
    change ContDiffAt ℝ 2 P (t,y) at h
    exact (((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (time y))).unique hy
  have limit : Tendsto (fun s : ℝ => x+s • v) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun s : ℝ => x+s • v) 0 from
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt).tendsto
  have same := limit.eventually near
  have atBase : (t,x+(0:ℝ) • v) = (t,x) := by simp
  have h1 := (evalD u).comp_hasDerivAt_of_eq 0 spatial atBase.symm
  have dP := (reg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 spatial atBase.symm
  have h2 := field.hasFDerivAt.comp_hasDerivAt_of_eq 0 dP (congrArg P atBase.symm)
  have eq : H w u = fderiv ℝ R (P (t,x)) (flowSpaceDerivative P t x v) := by
    simpa [H,flowSpaceDerivative,w] using h1.unique (h2.congr_of_eventuallyEq same)
  have sym := (reg.isSymmSndFDerivAt (by norm_num)).eq u w
  convert (evalD w).comp_hasDerivAt t (time x) using 1
  simpa [H] using eq.symm.trans sym.symm

/-- Transport for the actual Cartesian derivative of a C² radial flow
on the time-space germs along one forward trajectory. Neither a
separately supplied Jacobian nor its variational equation is needed. -/
theorem radial_flow_derivative_transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ × E → E) (R Z : E → E) (x : E) (b : ℝ) (hb : 0 ≤ b)
    (hr : ContDiff ℝ 1 R) (hz : Differentiable ℝ Z)
    (reg : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 2 P (t,x))
    (ode : ∀ t ∈ Icc 0 b, ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => P (s,y)) (R (P (t,y))) t)
    (base : (fun y => P (0,y)) =ᶠ[𝓝 x] id)
    (bracket : ∀ t ∈ Icc 0 b, fderiv ℝ Z (P (t,x)) (R (P (t,x))) -
      fderiv ℝ R (P (t,x)) (Z (P (t,x))) = Z (P (t,x))) :
    fderiv ℝ (fun y => P (b,y)) x (R x) = R (P (b,x)) ∧
    fderiv ℝ (fun y => P (b,y)) x (Z x) = Real.exp (-b) • Z (P (b,x)) := by
  let γ := fun t => P (t,x)
  have vel (t) (ht : t ∈ Icc 0 b) : HasDerivAt γ (R (γ t)) t := (ode t ht).self_of_nhds
  have path : ContinuousOn γ (Icc 0 b) := fun t ht => (vel t ht).continuousAt.continuousWithinAt
  have at0 : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb⟩
  have atb : b ∈ Icc 0 b := ⟨hb,le_rfl⟩
  have J0 := (flow_space_hasFDerivAt P 0 x ((reg 0 at0).differentiableAt (by norm_num))).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq base)
  have Jb := (flow_space_hasFDerivAt P b x ((reg b atb).differentiableAt (by norm_num))).fderiv
  have x0 : γ 0 = x := base.self_of_nhds
  rw [Jb]
  simpa [x0,γ] using radial_frame_on_interval R Z γ (fun s => flowSpaceDerivative P s x) 0 b hb
    ((hr.continuous_fderiv (by norm_num)).comp_continuousOn path)
    (fun t _ => ⟨hr.differentiable (by norm_num) _,hz _⟩) vel bracket
    (fun v _ => by simp [J0])
    (fun t ht v _ => flow_space_variation P R t x v (reg t ht) (hr.differentiable (by norm_num) _) (ode t ht))

end
end Ericksen.Plane
