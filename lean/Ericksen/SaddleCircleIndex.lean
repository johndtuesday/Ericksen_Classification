import Ericksen.PlanarOrientationSplit
import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix
open scoped ComplexConjugate

/-- Winding of a nonvanishing loop, read by a continuous argument lift over
one positive traversal. The period relation is required at every starting angle. -/
def hasCircleIndex (γ : ℝ → ℂ) (k : ℤ) : Prop :=
  Continuous γ ∧ Function.Periodic γ (2*Real.pi) ∧ (∀ t,γ t≠0) ∧ ∃ A : ℝ → ℝ,Continuous A ∧
    (∀ t,circleMap 0 ‖γ t‖ (A t)=γ t) ∧ ∀ t,A (t+2*Real.pi)=A t+2*Real.pi*k

/-- The integer read by a continuous argument lift is unique. -/
theorem circle_index_unique {γ : ℝ → ℂ} {k j : ℤ} (hk : hasCircleIndex γ k) (hj : hasCircleIndex γ j) :
    k=j := by
  obtain ⟨_,_,nz,A,cA,a,turnA⟩:=hk
  obtain ⟨_,_,_,B,cB,b,turnB⟩:=hj
  let F:=fun t=>A t-B t
  have unit (t) : circleMap 0 1 (F t)=1 := by
    have nn:‖γ t‖≠0:=norm_ne_zero_iff.mpr (nz t)
    have eq:=circleMap_zero_div ‖γ t‖ ‖γ t‖ (A t) (B t)
    rw [a,b,div_self (nz t),div_self nn] at eq
    exact eq.symm
  have loc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have near:=((cA.sub cB).continuousAt (x:=t)).eventually
      (Metric.ball_mem_nhds (F t) (show 0<2*Real.pi by positivity))
    filter_upwards [near] with u hu
    exact eq_of_circleMap_eq (c:=0) (R:=1) one_ne_zero (by change F u∈Metric.ball (F t) _ at hu;exact hu)
      ((unit u).trans (unit t).symm)
  have same:=loc.apply_eq_of_preconnectedSpace (0+2*Real.pi) 0
  change A (0+2*Real.pi)-B (0+2*Real.pi)=A 0-B 0 at same
  rw [turnA,turnB] at same
  have eq : (2*Real.pi)*(k:ℝ)=(2*Real.pi)*(j:ℝ):=by linarith only [same]
  exact_mod_cast mul_left_cancel₀ (by positivity : 2*Real.pi≠0) eq

/-- A loop strictly closer to β times the reflected circle than that circle
is to the origin has index minus one. The lift uses the principal argument
only on the disk of radius one about one. -/
theorem reflected_circle_index {γ : ℝ → ℂ} {β : ℂ} {r : ℝ} (hr : 0<r) (nb : β≠0)
    (reg : Continuous γ) (turn : Function.Periodic γ (2*Real.pi))
    (near : ∀ t,‖γ t-β*conj (circleMap 0 r t)‖<‖β*conj (circleMap 0 r t)‖) : hasCircleIndex γ (-1) := by
  let B:=fun t=>β*conj (circleMap 0 r t)
  have bn t : B t≠0:=mul_ne_zero nb ((map_ne_zero (starRingEnd ℂ)).mpr (circleMap_ne_center hr.ne'))
  have cb : Continuous B:=continuous_const.mul (Complex.continuous_conj.comp (continuous_circleMap 0 r))
  have pb : Function.Periodic B (2*Real.pi):=fun t=>by simp only [B,periodic_circleMap 0 r t]
  let G:=fun t=>γ t/B t
  have cg : Continuous G:=reg.div cb bn
  have gp t : G t∈Complex.slitPlane := by
    have bound : ‖G t-1‖<1:=by
      rw [show G t-1=(γ t-B t)/B t by change γ t/B t-1=_;field_simp [bn t]]
      rw [norm_div,div_lt_one (norm_pos_iff.mpr (bn t))]
      exact near t
    simpa using Complex.mem_slitPlane_of_norm_lt_one bound
  have factor (t) : B t*G t=γ t:=by change B t*(γ t/B t)=_;field_simp [bn t]
  have gn t : γ t≠0:=by
    intro bad;have lt:=near t
    simp [bad] at lt
  let A:=fun t=>Complex.arg β-t+Complex.arg (G t)
  refine ⟨reg,turn,gn,A,(continuous_const.sub continuous_id).add (continuous_iff_continuousAt.mpr
    (fun t=>(Complex.continuousAt_arg (gp t)).comp cg.continuousAt)),?_,?_⟩
  · intro t
    have reflected : conj (circleMap 0 r t)=circleMap 0 r (-t) := by
      simp [circleMap_zero,←Complex.exp_conj]
    have polar (w : ℂ) : circleMap 0 ‖w‖ (Complex.arg w)=w := by
      simpa only [circleMap_zero] using Complex.norm_mul_exp_arg_mul_I w
    have lengths : ‖γ t‖=(‖β‖*r)*‖G t‖:=by
      rw [←factor t,norm_mul];simp [B,abs_of_pos hr]
    rw [lengths,show A t=(Complex.arg β+(-t))+Complex.arg (G t) by dsimp [A];ring,
      ←circleMap_zero_mul,←circleMap_zero_mul,polar,polar,←reflected]
    exact factor t
  · intro t
    have per : G (t+2*Real.pi)=G t:=by simp only [G,turn t,pb t]
    simp [A,per];ring

end
end Ericksen.Plane.Dilation
