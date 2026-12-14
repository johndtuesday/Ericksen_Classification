import Ericksen.StablePhysicalRank

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- The Cartesian joint observation is locally open throughout a neighborhood
of any actual adapted rank-two ray, including a ray on the exceptional
curve. Both columns are obtained from the original great-circle derivatives. -/
theorem rank_ray_submersion {F : V → V} (p q : V) (r : ℝ) (hr : 0<r) (E : Mat) (ort : E.transpose*E=1)
    (reg : ContDiffAt ℝ 3 F (p+r • E 0))
    (eu : ∀ᶠ z in 𝓝 (p+r • E 0),fderiv ℝ F z (z-p)=F z-q)
    (pos : 0<angularCovector (sphereGram (pullMetric F) p r E) 0)
    (zero : angularCovector (sphereGram (pullMetric F) p r E) 1=0)
    (nb : gradientSpeedRate (circleGram (pullMetric F) p r E 1)≠0) :
    let R:=materialRankMap (pullMetric F) p
    ∀ᶠ y in 𝓝 (p+r • E 0),map R (𝓝 y)=𝓝 (R y) := by
  intro R
  let x:=p+r • E 0;let T:=pullMetric F
  let G:=sphereGram T p r E;let g:=circleGram T p r E;let v:=angularCovector G 0
  have rr : 0<coneRadius p x:=(cone_radius_ray p hr E ort).1 ▸ hr
  have gs : gradientSquare G=v^2:=by
    have z : angularCovector G 1=0:=zero
    simp [gradientSquare,Fin.sum_univ_two,v,z]
  have vs : coneSpeed T p x=v:=by
    obtain ⟨_,_,sq⟩:=cone_gradient_readings T p hr E ort
    change (coneSpeed T p x)^2=gradientSquare G at sq
    have nn : 0≤coneSpeed T p x:=Real.sqrt_nonneg _
    have pv : 0<v:=pos
    rw [gs] at sq;nlinarith
  have sm : ContDiffAt ℝ 2 R x:=material_rank_smooth T p x rr (vs ▸ pos) (cone_pull_metric_regular reg)
  have curve (i : Fin 2) : HasDerivAt (fun t=>R (coneCircle p r E i.succ t))
      (fderiv ℝ R x (r • E i.succ)) 0:=by
    have c0 : coneCircle p r E i.succ 0=x:=by simp [coneCircle,x]
    have dx:=sm.differentiableAt (by decide)
    have atc : DifferentiableAt ℝ R (coneCircle p r E i.succ 0):=c0 ▸ dx
    have actual:=atc.hasFDerivAt.comp_hasDerivAt 0 (cone_circle_velocity p r E i.succ)
    rw [c0] at actual;exact actual
  have obs (i : Fin 2) (t : ℝ) : R (coneCircle p r E i.succ t)=(g i t 0 0,gradientSquare (g i t)) :=
    (physical_rank_coordinates T p hr (circleRuler E i t) (circle_ruler_orthogonal E ort i t)).symm
  have base (i) : g i 0=G:=by simp [g,G,sphereGram,circleGram,circle_ruler_zero,coneCircle]
  have jet:=physical_radius_angular_jets p q r hr.ne' E (reg.of_le (by decide)) eu
  have col (i : Fin 2) : fderiv ℝ R x (r • E i.succ)=(angularCovector G i,2*v*gradientSpeedRate (g i)) := by
    have dv (j : Fin 2) : DifferentiableAt ℝ (fun t=>angularCovector (g i t) j) 0 :=
      (differentiableAt_const _).mul (parallel_curve_differentiable T p r E i (pullMetric_diff F (reg.of_le (by decide))) j.succ 0)
    have h:=gradient_speed_derivative (g i) pos (by rw [base]) (by rw [base,zero]) (dv 0).hasDerivAt (dv 1).hasDerivAt
    have ds : HasDerivAt (fun t=>gradientSquare (g i t)) (2*v*gradientSpeedRate (g i)) 0:=h.2 ▸ h.1
    exact (curve i).unique (((jet.1 i).prodMk ds).congr_of_eventuallyEq (Eventually.of_forall (obs i)))
  apply stable_rank_minor R x (r • E (Fin.succ (0:Fin 2))) (r • E (Fin.succ (1:Fin 2))) sm
  rw [col 0,col 1,show angularCovector G 1=0 from zero]
  change v*(2*v*gradientSpeedRate (g 1))-0*_=0 → False
  simp only [zero_mul,sub_zero]
  exact mul_ne_zero pos.ne' (mul_ne_zero (mul_ne_zero (by norm_num) pos.ne') nb)

end
end Ericksen.Plane.Dilation
