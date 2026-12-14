import Ericksen.DenseAngularGeometry

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix Meridian

/-- A two-sided bound on any set accumulating at the north pole removes
the logarithmic Legendre mode, even when that set misses open intervals. -/
theorem sparse_legendre_polynomial {C A B T : ℝ} {S : Set ℝ}
    (inside : S ⊆ Ioo (-1:ℝ) 1) (north : (1:ℝ) ∈ closure S)
    (bounded : ∀ t ∈ S, |legendreExtension C A B t| ≤ T) :
    B=0 ∧ ∀ t : ℝ,legendreExtension C A B t=(C/6-A)+(3*A)*t^2 := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp north
  have ix : Tendsto (fun x : ℝ => x) (𝓝[S] 1) (𝓝 1) := nhdsWithin_le_nhds
  have poly : Tendsto angularQuadratic (𝓝[S] (1:ℝ)) (𝓝 (3*1^2-1)) :=
    (tendsto_const_nhds.mul (ix.pow 2)).sub tendsto_const_nhds
  have inf := angular_log_mode_at_pole.mono_left (nhdsWithin_mono _ (show S ⊆ Iio (1:ℝ) from fun t ht => (inside ht).2))
  have inS : ∀ᶠ t in 𝓝[S] (1:ℝ),t∈S := self_mem_nhdsWithin
  have bz : B=0 := by
    rcases lt_trichotomy B 0 with neg|eq|pos
    · have top := ((tendsto_const_nhds (x := -A)).mul poly).add_atTop (inf.const_mul_atTop (neg_pos.mpr neg))
      obtain ⟨t,ht,h⟩ := (inS.and (top.eventually_gt_atTop (T+C/6))).exists
      have low := (abs_le.mp (bounded t ht)).1
      dsimp only [Pi.add_apply,Pi.mul_apply,legendreExtension] at low h
      linarith only [low,h]
    · exact eq
    · have top := ((tendsto_const_nhds (x := A)).mul poly).add_atTop (inf.const_mul_atTop pos)
      obtain ⟨t,ht,h⟩ := (inS.and (top.eventually_gt_atTop (T-C/6))).exists
      have high := (abs_le.mp (bounded t ht)).2
      dsimp only [Pi.add_apply,Pi.mul_apply,legendreExtension] at high h
      linarith only [high,h]
  refine ⟨bz,fun t => ?_⟩
  simp only [legendreExtension,angularQuadratic,bz,zero_mul,add_zero]; ring

/-- Analytic extensions of squared norm and signed latitude from the
same physical germ force a strictly positive norm on the entire open
arc. This follows from the squared volume equation across the arc. -/
theorem analytic_volume_norm_positive {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u))
    {N y : ℝ → ℝ} (ng : N =ᶠ[𝓝 u] meridianNormProfile G) (yg : y =ᶠ[𝓝 u] meridianLatitude G)
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1)) :
    ∀ t ∈ Ioo (-1:ℝ) 1,0<N t := by
  let P := fun t => (deriv y t)^2*k^2*(N t)^3
  have ap : AnalyticOnNhd ℝ P (Ioo (-1:ℝ) 1) := fun t ht =>
    (((ay t ht).deriv.pow 2).mul analyticAt_const).mul ((an t ht).pow 3)
  have posU : 0<N u := ng.self_of_nhds ▸ (physical_unit_arc_bounds hu m).1
  have germ : P =ᶠ[𝓝 u] fun _ => 1 := by
    filter_upwards [(one_meridian_angular_equations hu m).2,ng,yg.deriv,
      (an u hu).continuousAt.eventually (lt_mem_nhds posU)] with t dv n y' pn
    rw [←n] at dv
    have nz := (mul_pos hk (pow_pos (Real.sqrt_pos.mpr pn) 3)).ne'
    have one := (div_eq_iff nz).mp (y'.trans dv.deriv).symm
    have two := congrArg (fun x : ℝ => x^2) one
    dsimp only at two
    rw [mul_pow,mul_pow,←pow_mul,show 3*2=2*3 by decide,pow_mul,Real.sq_sqrt pn.le] at two
    dsimp only [P]; linear_combination -two
  have eq := ap.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (1:ℝ))
    (fun _ _ => analyticAt_const) isPreconnected_Ioo hu germ
  intro t ht
  by_contra! neg
  have bad := eq ht
  change (deriv y t)^2*k^2*(N t)^3=1 at bad
  have nonpos : (N t)^3≤0 := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (N t)) neg]
  linarith only [bad,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg (deriv y t)) (sq_nonneg k)) nonpos]

/-- Positivity at the equator and a uniform lower bound on northward
samples give a uniform positive floor for the entire even quadratic. -/
theorem polynomial_arc_floor {a b l : ℝ} {S : Set ℝ} (ha : 0<a) (hl : 0<l)
    (north : (1:ℝ)∈closure S) (low : ∀ t∈S,l≤a+b*t^2) :
    ∃ m : ℝ,0<m ∧ ∀ t∈Icc (-1:ℝ) 1,m≤a+b*t^2 := by
  have cl : IsClosed {t : ℝ | l≤a+b*t^2} := isClosed_le continuous_const (by fun_prop)
  have ep := closure_minimal (show S ⊆ {t : ℝ | l≤a+b*t^2} from fun t ht => low t ht) cl north
  change l≤a+b*(1:ℝ)^2 at ep
  rw [one_pow,mul_one] at ep
  refine ⟨min a l,lt_min ha hl,?_⟩
  intro t ht
  rcases le_total 0 b with pos|neg
  · exact (min_le_left a l).trans (le_add_of_nonneg_right (mul_nonneg pos (sq_nonneg t)))
  · have w : 0≤1-t^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith only [ht.1])]
    exact (min_le_right a l).trans (ep.trans (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg neg w]))

end
end Ericksen.Plane
