import Ericksen.AngularMarkRebasing
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix Meridian

/-- Analytic continuation of the locally constant physical angular
pressure operator gives the common Legendre forcing on the open arc. -/
theorem continue_angular_pressure {N : ℝ → ℝ} {u C : ℝ} (hu : u∈Ioo (-1:ℝ) 1)
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (germ : angularNormOperator N =ᶠ[𝓝 u] fun _ => C) :
    ∀ t ∈ Ioo (-1:ℝ) 1,HasDerivAt (fun s => (1-s^2)*deriv N s) (C-6*N t) t := by
  have dg (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) : AnalyticAt ℝ (fun s => (1-s^2)*deriv N s) t :=
    (analyticAt_const.sub (analyticAt_id.pow 2)).mul (an t ht).deriv
  have ao : AnalyticOnNhd ℝ (angularNormOperator N) (Ioo (-1:ℝ) 1) := fun t ht =>
    (analyticAt_const.mul (an t ht)).add (dg t ht).deriv
  have eq := ao.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => C)
    (fun _ _ => analyticAt_const) isPreconnected_Ioo hu germ
  intro t ht
  have val := eq ht
  change 6*N t+deriv _ t=C at val
  exact (show deriv (fun s => (1-s^2)*deriv N s) t=C-6*N t by linarith only [val]) ▸ (dg t ht).differentiableAt.hasDerivAt

/-- Continue the squared angular volume identity analytically. The
derivative cannot cross zero on the connected arc, so the positive
orientation at the physical germ gives the signed identity everywhere. -/
theorem continue_angular_volume {N y : ℝ → ℝ} {u k : ℝ} (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k)
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1))
    (pos : ∀ t ∈ Ioo (-1:ℝ) 1,0<N t)
    (germ : ∀ᶠ t in 𝓝 u,HasDerivAt y (1/(k*(Real.sqrt (N t))^3)) t) :
    ∀ t ∈ Ioo (-1:ℝ) 1,HasDerivAt y (1/(k*(Real.sqrt (N t))^3)) t := by
  let P := fun t => (deriv y t)^2*k^2*(N t)^3
  have ap : AnalyticOnNhd ℝ P (Ioo (-1:ℝ) 1) := fun t ht =>
    (((ay t ht).deriv.pow 2).mul analyticAt_const).mul ((an t ht).pow 3)
  have reduce (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) : (deriv y t*(k*(Real.sqrt (N t))^3))^2=P t := by
    dsimp [P]; rw [mul_pow,mul_pow,←pow_mul,show 3*2=2*3 by decide,pow_mul,Real.sq_sqrt (pos t ht).le]; ring
  have g : P =ᶠ[𝓝 u] fun _ => 1 := by
    filter_upwards [germ,isOpen_Ioo.mem_nhds hu] with t dv ht
    have z := (div_eq_iff (mul_pos hk (pow_pos (Real.sqrt_pos.mpr (pos t ht)) 3)).ne').mp dv.deriv.symm
    rw [←reduce t ht,←z]; norm_num
  have eq := ap.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (1:ℝ))
    (fun _ _ => analyticAt_const) isPreconnected_Ioo hu g
  have atU : 0<deriv y u := by rw [germ.self_of_nhds.deriv]; exact one_div_pos.mpr (mul_pos hk (pow_pos (Real.sqrt_pos.mpr (pos u hu)) 3))
  have cy : ContinuousOn (deriv y) (Ioo (-1:ℝ) 1) := fun t ht => (ay t ht).deriv.continuousAt.continuousWithinAt
  intro t ht
  have positive : 0<deriv y t := by
    by_contra! h
    obtain ⟨v,hv,zero⟩ := isPreconnected_Ioo.intermediate_value ht hu cy (show (0:ℝ)∈Icc (deriv y t) (deriv y u) from ⟨h,atU.le⟩)
    have bad := eq hv
    change (deriv y v)^2*k^2*(N v)^3=1 at bad
    rw [zero] at bad; norm_num at bad
  have den := mul_pos hk (pow_pos (Real.sqrt_pos.mpr (pos t ht)) 3)
  have sq := (reduce t ht).trans (eq ht)
  have one : deriv y t*(k*(Real.sqrt (N t))^3)=1 := (sq_eq_sq₀ (mul_pos positive den).le zero_le_one).mp (by simpa only [one_pow] using sq)
  exact ((eq_div_iff den.ne').mpr one) ▸ (ay t ht).differentiableAt.hasDerivAt

/-- Two analytic scalar extensions from one physical unit-meridian germ
suffice for the calibrated angular profiles. Uniform positive norm bounds,
continuous latitude up to both poles, and unit absolute pole readings
are required. The pole orientation follows from signed volume. -/
theorem one_mark_analytic_angular_rigidity {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u))
    (N y : ℝ → ℝ) (nGerm : N =ᶠ[𝓝 u] meridianNormProfile G) (yGerm : y =ᶠ[𝓝 u] meridianLatitude G)
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1))
    (bounds : ∃ A B : ℝ,0<A ∧ ∀ t ∈ Ioo (-1:ℝ) 1,A≤N t ∧ |N t|≤B)
    (ct : ContinuousOn y (Icc (-1:ℝ) 1)) (south : |y (-1)|=1) (north : |y 1|=1) :
    ∃ α γ : ℝ,0<α ∧ (∀ t ∈ Ioo (-1:ℝ) 1,N t=α+γ*t^2) ∧
      (∀ t ∈ Icc (-1:ℝ) 1,y t=t/(k*α*Real.sqrt (α+γ*t^2))) ∧ (k*α)^2*(α+γ)=1 := by
  obtain ⟨⟨C,force⟩,vol⟩ := one_meridian_angular_equations hu m
  have jet : (fun t => (1-t^2)*deriv N t) =ᶠ[𝓝 u] fun t => (1-t^2)*deriv (meridianNormProfile G) t :=
    (Filter.EventuallyEq.rfl.mul nGerm.deriv)
  have g : angularNormOperator N =ᶠ[𝓝 u] fun _ => C :=
    ((Filter.EventuallyEq.rfl.mul nGerm).add jet.deriv).trans force
  obtain ⟨A,B,hA,bd⟩ := bounds
  have pos t ht := lt_of_lt_of_le hA (bd t ht).1
  have globalVol := continue_angular_volume hu hk an ay pos (by
    filter_upwards [vol,nGerm,yGerm.eventuallyEq_nhds] with t h n yEq
    rw [n]; exact h.congr_of_eventuallyEq yEq)
  obtain ⟨s,n⟩ := angular_volume_orients_poles y ct (fun t ht => by
    rw [(globalVol t ht).deriv]; exact one_div_pos.mpr (mul_pos hk (pow_pos (Real.sqrt_pos.mpr (pos t ht)) 3))) south north
  exact bounded_angular_quotient_rigidity N y C k hk (fun t ht => (an t ht).contDiffAt.contDiffWithinAt)
    (continue_angular_pressure hu an g) ⟨A,B,hA,bd⟩ ct globalVol s n

end
end Ericksen.Plane
