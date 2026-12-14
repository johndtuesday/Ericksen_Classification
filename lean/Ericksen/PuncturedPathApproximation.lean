import Ericksen.PuncturedCoveringMap
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local
open scoped unitInterval

/-- Polynomial approximation of a scalar path with both endpoint values
prescribed and arbitrarily small uniform error. -/
theorem endpoint_polynomial_approximation (f : C(I,ℝ)) {ε : ℝ} (pos : 0<ε) :
    ∃ g : ℝ→ℝ,ContDiff ℝ 1 g ∧ g 0=f 0 ∧ g 1=f 1 ∧ ∀ s : I,|g s-f s|<ε := by
  obtain ⟨P,close⟩:=exists_polynomial_near_continuousMap 0 1 f (ε/4) (by positivity)
  have err (s : I) : |P.eval (s:ℝ)-f s|<ε/4:=(ContinuousMap.norm_lt_iff _ (by positivity : 0<ε/4)).mp close s
  let g:=fun z : ℝ=>P.eval z+(1-z)*(f 0-P.eval 0)+z*(f 1-P.eval 1)
  refine ⟨g,?_,by simp [g],by simp [g],?_⟩
  · have smooth (Q : Polynomial ℝ) : ContDiff ℝ 1 (fun z : ℝ=>Q.eval z):=by
      induction Q using Polynomial.induction_on' with
      | add a b ha hb => simpa using ha.add hb
      | monomial n c => simp only [Polynomial.eval_monomial];exact contDiff_const.mul (contDiff_id.pow n)
    exact ((smooth P).add ((contDiff_const.sub contDiff_id).mul contDiff_const)).add (contDiff_id.mul contDiff_const)
  · intro s
    have a:=abs_lt.mp (err s)
    have b:=abs_lt.mp (err 0); have c:=abs_lt.mp (err 1)
    change -(ε/4)<P.eval 0-f 0 ∧ P.eval 0-f 0<ε/4 at b
    change -(ε/4)<P.eval 1-f 1 ∧ P.eval 1-f 1<ε/4 at c
    have lo:=s.2.1;have hi:=s.2.2
    apply abs_lt.mpr; dsimp [g]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤ε/4-(P.eval 0-f 0) by linarith),
          mul_nonneg lo (show 0≤ε/4-(P.eval 1-f 1) by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤ε/4+(P.eval 0-f 0) by linarith),
          mul_nonneg lo (show 0≤ε/4+(P.eval 1-f 1) by linarith)]

/-- A continuous Cartesian path admits arbitrarily close C¹ approximations
on the entire real parameter line with the same two endpoints. The
uniform estimate is on the closed path interval. -/
theorem endpoint_cartesian_approximation (f : I→V) (ct : Continuous f) {ε : ℝ} (pos : 0<ε) :
    ∃ g : ℝ→V,ContDiff ℝ 1 g ∧ g 0=f 0 ∧ g 1=f 1 ∧ ∀ s : I,‖g s-f s‖<ε := by
  let h:=fun i : Fin 3=>(⟨fun s=>f s i,(continuous_apply i).comp ct⟩ : C(I,ℝ))
  choose g reg z o close using fun i=>endpoint_polynomial_approximation (h i) pos
  refine ⟨fun t i=>g i t,contDiff_pi.mpr reg,funext z,funext o,fun s=>(pi_norm_lt_iff pos).mpr ?_⟩
  intro i;exact close i s

/-- A continuous path in punctured space has a positive minimum
distance to the omitted center, including both endpoints. -/
theorem path_clearance (p : V) (f : I→V) (ct : Continuous f) (away : ∀ t,f t≠p) :
    ∃ ε : ℝ,0<ε ∧ ∀ t,ε≤‖f t-p‖ := by
  obtain ⟨s,_,small⟩:=isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set I).Nonempty) ((ct.sub continuous_const).norm.continuousOn)
  exact ⟨‖f s-p‖,norm_pos_iff.mpr (sub_ne_zero.mpr (away s)),fun t=>small (mem_univ t)⟩

end
end Ericksen.Plane.Dilation
