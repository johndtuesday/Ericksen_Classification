import Ericksen.SphereIndexLocalization

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology

/-- A zero-index loop has a periodic continuous complex logarithm. Both
its modulus and its direction are retained by the lift. -/
theorem zero_winding_periodic_log {f : ℝ → ℂ} (h : hasCircleIndex f 0) :
    ∃ L : ℝ → ℂ,Continuous L ∧ Function.Periodic L (2*Real.pi) ∧ ∀ t,Complex.exp (L t)=f t := by
  obtain ⟨cf,pf,nz,B,cB,polar,inc⟩:=h
  let L (t : ℝ):=((Real.log ‖f t‖:ℝ):ℂ)+(B t:ℂ)*Complex.I
  refine ⟨L,(Complex.continuous_ofReal.comp (cf.norm.log fun t=>norm_ne_zero_iff.mpr (nz t))).add
    ((Complex.continuous_ofReal.comp cB).mul continuous_const),fun t=>by simp [L,pf t,inc t],fun t=>?_⟩
  dsimp only [L];rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (nz t)),←circleMap_zero]
  exact polar t

/-- A periodic continuous complex trace extends to the plane across the
marked circle. The extension is zero near the center. -/
theorem extend_periodic_circle_trace (L : ℝ → ℂ) (cL : Continuous L)
    (period : Function.Periodic L (2*Real.pi)) (p : ℂ) (r : ℝ) (hr : 0<r) :
    ∃ G : ℂ → ℂ,Continuous G ∧ (∀ᶠ z in 𝓝 p,G z=0) ∧ ∀ t,G (circleMap p r t)=L t := by
  let g : Real.Angle → ℂ:=period.lift
  have cg : Continuous g:=continuous_coinduced_dom.mpr cL
  let weight (z : ℂ):=max 0 (2*‖z-p‖/r-1)
  let G (z : ℂ):=(weight z:ℂ)*g ((z-p).arg : Real.Angle)
  have cw : Continuous weight:=by unfold weight;fun_prop
  have near : ∀ᶠ z in 𝓝 p,G z=0 := by
    filter_upwards [Metric.ball_mem_nhds p (show 0<r/2 by positivity)] with z hz
    have small : ‖z-p‖<r/2:=by simpa only [Metric.mem_ball,dist_eq_norm] using hz
    have zero : weight z=0:=max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hr).mpr (by linarith)))
    simp [G,zero]
  refine ⟨G,continuous_iff_continuousAt.mpr (fun z=>?_ ),near,fun t=>?_⟩
  · by_cases eq : z=p
    · subst z
      exact (continuousAt_congr near).mpr continuousAt_const
    · have arg := (Complex.continuousAt_arg_coe_angle (sub_ne_zero.mpr eq)).comp (f:=fun w : ℂ=>w-p)
          (continuousAt_id.sub (continuousAt_const (y:=p)))
      exact (Complex.continuous_ofReal.comp cw).continuousAt.mul (cg.continuousAt.comp arg)
  · have arg : ((circleMap 0 r t).arg : Real.Angle)=(t:Real.Angle) := by
      simpa only [circleMap_zero,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.Angle.sin_coe,Real.Angle.cos_coe] using
        Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr (t:Real.Angle)
    have unit : weight (circleMap p r t)=1 := by
      norm_num [weight,circleMap_sub_center,abs_of_pos hr,hr.ne']
    simp only [G,unit,Complex.ofReal_one,one_mul,circleMap_sub_center,arg,g]
    rfl

/-- A zero-index loop on any positive-radius circle is the exact boundary
trace of a continuous nowhere-zero plane field. -/
theorem zero_winding_fill {f : ℝ → ℂ} (h : hasCircleIndex f 0) (p : ℂ) (r : ℝ) (hr : 0<r) :
    ∃ G : ℂ → ℂ,Continuous G ∧ (∀ z,G z≠0) ∧ ∀ t,G (circleMap p r t)=f t := by
  obtain ⟨L,cL,per,lift⟩:=zero_winding_periodic_log h
  obtain ⟨B,cB,_,rim⟩:=extend_periodic_circle_trace L cL per p r hr
  exact ⟨fun z=>Complex.exp (B z),Complex.continuous_exp.comp cB,fun _=>Complex.exp_ne_zero _,
    fun t=>(congrArg Complex.exp (rim t)).trans (lift t)⟩

end
end Ericksen.Plane.Dilation
