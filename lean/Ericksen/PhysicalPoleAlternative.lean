import Ericksen.PhysicalLegendreExtension
import Ericksen.ScalarArcRankObstruction

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix Meridian

/-- A nonnegative open-arc Legendre norm is bounded above. Reflection
cancels the odd logarithmic mode and leaves a bounded polynomial. -/
theorem nonnegative_legendre_bounded (C A B : ℝ)
    (pos : ∀ t ∈ Ioo (-1:ℝ) 1,0≤legendreExtension C A B t) :
    ∃ M : ℝ,∀ t ∈ Ioo (-1:ℝ) 1,|legendreExtension C A B t|≤M := by
  refine ⟨2*(|C/6|+2*|A|),?_⟩
  intro t ht
  have sym : legendreExtension C A B t+legendreExtension C A B (-t)=2*(C/6+A*angularQuadratic t) := by
    simp only [legendreExtension,angularQuadratic,angularLogMode,angularEndpointLog,neg_sq,sub_neg_eq_add,←sub_eq_add_neg]; ring
  have neg : -t∈Ioo (-1:ℝ) 1 := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have weight : 0≤1-t^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (show 0≤1+t by linarith only [ht.1])]
  have bound : |angularQuadratic t|≤2 := by unfold angularQuadratic; rw [abs_le]; constructor <;> nlinarith only [weight,sq_nonneg t]
  have prod := le_abs_self (A*angularQuadratic t)
  rw [abs_mul] at prod
  rw [abs_of_nonneg (pos t ht)]
  linarith only [sym,pos (-t) neg,prod,mul_le_mul_of_nonneg_left bound (abs_nonneg A),le_abs_self (C/6)]

private theorem analytic_sqrt_at {f : ℝ → ℝ} {x : ℝ} (an : AnalyticAt ℝ f x) (pos : 0<f x) :
    AnalyticAt ℝ (fun t => Real.sqrt (f t)) x := by
  have e : AnalyticAt ℝ (fun t => Real.exp (Real.log (f t)*(1/2))) x :=
    analyticAt_rexp.comp (((analyticAt_log pos).comp an).mul analyticAt_const)
  apply e.congr
  filter_upwards [an.continuousAt.eventually (lt_mem_nhds pos)] with t h
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos h]

/-- A uniform positive floor for the continued norm constructs the
latitude extension from the physical volume law. It is an explicit
quadratic-norm primitive plus the constant fixed by the original mark;
the latitude is continuous at both poles. -/
theorem physical_latitude_extension_of_floor {d : V} {G : P → P} {k u C A B : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u))
    (germ : legendreExtension C A B =ᶠ[𝓝 u] meridianNormProfile G)
    (floor : ∃ l : ℝ,0<l ∧ ∀ t ∈ Ioo (-1:ℝ) 1,l≤legendreExtension C A B t) :
    ∃ α γ δ : ℝ,0<α ∧ (∀ t ∈ Ioo (-1:ℝ) 1,legendreExtension C A B t=α+γ*t^2) ∧
      let y := fun t : ℝ => δ+t/(k*α*Real.sqrt (α+γ*t^2))
      y =ᶠ[𝓝 u] meridianLatitude G ∧ AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1) ∧ ContinuousOn y (Icc (-1:ℝ) 1) := by
  let N := legendreExtension C A B
  obtain ⟨l,hl,low⟩ := floor
  have pos t ht : 0<N t := lt_of_lt_of_le hl (low t ht)
  obtain ⟨M,hi⟩ := nonnegative_legendre_bounded C A B (fun t ht => (pos t ht).le)
  obtain ⟨⟨c,pr⟩,vol⟩ := one_meridian_angular_equations hu m
  have jet : (fun t => (1-t^2)*deriv N t) =ᶠ[𝓝 u] fun t => (1-t^2)*deriv (meridianNormProfile G) t :=
    Filter.EventuallyEq.rfl.mul germ.deriv
  have eq : angularNormOperator N =ᶠ[𝓝 u] fun _ => c := ((Filter.EventuallyEq.rfl.mul germ).add jet.deriv).trans pr
  have an := legendre_extension_analytic C A B
  obtain ⟨α,γ,ha,form⟩ := bounded_homogeneous_angular_norm N c (fun t ht => (an t ht).contDiffAt.contDiffWithinAt)
    (continue_angular_pressure hu an eq) ⟨M,hi⟩ (pos 0 (by constructor <;> norm_num))
  have ci : IsClosed {t : ℝ | l≤α+γ*t^2} := isClosed_le continuous_const (by fun_prop)
  have inc : Ioo (-1:ℝ) 1 ⊆ {t : ℝ | l≤α+γ*t^2} := fun t ht => (low t ht).trans_eq (form t ht)
  have extBound := closure_minimal inc ci
  rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at extBound
  have positive (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : 0<α+γ*t^2 := lt_of_lt_of_le hl (extBound ht)
  let v := fun t : ℝ => t/(k*α*Real.sqrt (α+γ*t^2))
  have zero : ∀ᶠ t in 𝓝 u,HasDerivAt (fun s => meridianLatitude G s-v s) 0 t := by
    filter_upwards [vol,germ,isOpen_Ioo.mem_nhds hu] with t dv e ht
    rw [←e] at dv
    change HasDerivAt (meridianLatitude G) (1/(k*Real.sqrt (N t)^3)) t at dv
    rw [form t ht] at dv
    simpa only [sub_self] using dv.sub (quadratic_volume_primitive α γ k t ha hk (positive t (Ioo_subset_Icc_self ht)))
  let δ := meridianLatitude G u-v u
  have localEq := stationary_longitude_germ (f:=fun t => meridianLatitude G t-v t) (zero.mono fun t h => by apply h.hasFDerivAt.congr_fderiv; ext; simp)
  have reg (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : AnalyticAt ℝ (fun s => δ+v s) t := by
    have n : AnalyticAt ℝ (fun s : ℝ => α+γ*s^2) t := analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
    exact analyticAt_const.add (analyticAt_id.div (analyticAt_const.mul (analytic_sqrt_at n (positive t ht)))
      (mul_pos (mul_pos hk ha) (Real.sqrt_pos.mpr (positive t ht))).ne')
  refine ⟨α,γ,δ,ha,form,?_,fun t ht => reg t (Ioo_subset_Icc_self ht),fun t ht => (reg t ht).continuousAt.continuousWithinAt⟩
  filter_upwards [localEq] with t h
  change δ+v t=meridianLatitude G t
  exact (sub_eq_iff_eq_add.mp h).symm

/-- On an original rank-one patch the norm always has its explicit
analytic continuation. If it stays uniformly positive, the explicit
continued latitude must fail the unit absolute value test at a pole. -/
theorem rank_one_physical_pole_alternative {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {k u : ℝ} (hu : u∈Ioo (-1:ℝ) 1) (b : PhysicalSimilarityPatch d G k (unitMeridian u)) :
    ∃ C A B : ℝ, let N := legendreExtension C A B
      N =ᶠ[𝓝 u] meridianNormProfile G ∧ AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1) ∧
      ((∃ l : ℝ,0<l ∧ ∀ t ∈ Ioo (-1:ℝ) 1,l≤N t) →
        ∃ α γ δ : ℝ,0<α ∧ (∀ t ∈ Ioo (-1:ℝ) 1,N t=α+γ*t^2) ∧
          let y := fun t : ℝ => δ+t/(k*α*Real.sqrt (α+γ*t^2))
          y =ᶠ[𝓝 u] meridianLatitude G ∧ AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1) ∧
          ContinuousOn y (Icc (-1:ℝ) 1) ∧ (|y (-1)|≠1 ∨ |y 1|≠1)) := by
  obtain ⟨hk,⟨m⟩⟩ := physical_similarity_patch_realizes pos inj b
  obtain ⟨C,A,B,an,germ,_⟩ := physical_norm_analytic_extension hu m
  refine ⟨C,A,B,germ,an,?_⟩
  intro floor
  obtain ⟨α,γ,δ,ha,form,yGerm,ay,ct⟩ := physical_latitude_extension_of_floor hu hk m germ floor
  refine ⟨α,γ,δ,ha,form,yGerm,ay,ct,?_⟩
  by_contra! poles
  obtain ⟨l,hl,low⟩ := floor
  obtain ⟨M,upper⟩ := nonnegative_legendre_bounded C A B (fun t ht => hl.le.trans (low t ht))
  exact analytic_scalar_arc_excludes_rank_one pos inj hu b _ _ germ yGerm an ay
    ⟨l,M,hl,fun t ht => ⟨low t ht,upper t ht⟩⟩ ct poles.1 poles.2

end
end Ericksen.Plane
