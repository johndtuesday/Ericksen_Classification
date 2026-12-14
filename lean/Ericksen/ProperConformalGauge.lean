import Ericksen.CompactFlowJets
import Ericksen.ProperTimeDifferential

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- Conformal multiplier applied to both rulers using the time of the chosen
rotating ruler. -/
def properGauge (ε : ℝ) (p x : V) := Real.exp (-2*ε*properLogTime ε p x)

/-- The physical conformal multiplier is exactly the ratio of the marked
and current squared radii, including at zero zoom. -/
theorem proper_gauge_radius (ε : ℝ) (p x : V) (hp : p≠0) (hx : p+ε • x≠0) :
    properGauge ε p x=dot p p/dot (p+ε • x) (p+ε • x) := by
  have positive (v : V) (h : v≠0) : 0<dot v v:=lt_of_le_of_ne
    (Finset.sum_nonneg fun i _=>mul_self_nonneg _) (fun e=>h (dotProduct_self_eq_zero.mp e.symm))
  by_cases e : ε=0
  · subst ε;simp [properGauge,(positive p hp).ne']
  have law (b : ℝ) : -2*ε*(b/(2*ε))= -b:=by field_simp;ring
  rw [properGauge,properLogTime,if_neg e,law,Real.exp_neg,Real.exp_log (div_pos (positive _ hx) (positive _ hp)),inv_div]

/-- All spatial derivatives of the common conformal multiplier converge
uniformly on each compact Cartesian set to the derivatives of one. -/
theorem proper_gauge_compact_jets (ε : ℕ → ℝ) (p : ℕ → V) (p₀ : V) (hp : p₀≠0)
    (small : Tendsto ε atTop (𝓝 0)) (mark : Tendsto p atTop (𝓝 p₀))
    (K : Set V) (cp : IsCompact K) (w : List (Fin 3)) :
    TendstoUniformlyOn (fun n=>cartWord (fun i _=>basisVector i) (properGauge (ε n) (p n)) w)
      (cartWord (fun i _=>basisVector i) (fun _=>1) w) atTop K := by
  let R:=fun y : (ℝ × V) × V=>(y.1.1,y.1.2,y.2)
  let F:=fun y : (ℝ × V) × V=>properGauge y.1.1 y.1.2 y.2
  have h (x : V) : AnalyticAt ℝ F ((0,p₀),x):=by
    have ar : AnalyticAt ℝ R ((0,p₀),x):=(analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    have atR : AnalyticAt ℝ (fun w : ℝ × V × V=>properLogTime w.1 w.2.1 w.2.2) (R ((0,p₀),x)):=proper_log_time_analytic p₀ x hp
    let B:=fun y : (ℝ × V) × V=> -2*y.1.1*properLogTime y.1.1 y.1.2 y.2
    have ab : AnalyticAt ℝ B ((0,p₀),x):=(analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).mul (atR.comp ar)
    exact (Real.contDiff_exp.contDiffAt (n:=ω) (x:=B ((0,p₀),x))).analyticAt.comp ab
  simpa only [F,properGauge,mul_zero,zero_mul,Real.exp_zero] using
    compact_parameter_jets F (fun n=>(ε n,p n)) (0,p₀) K cp (small.prodMk_nhds mark) (fun x _=>h x) w

/-- A common conformal multiplier preserves the ratio of squared speeds,
the orbit connection and the normalized horizontal metric after
factoring out its common multiplier. -/
theorem proper_gauge_quotient (ε : ℝ) (p x : V) (U V₀ a b h : ℝ) :
    let c:=properGauge ε p x
    (c*V₀)/(c*U)=V₀/U ∧ (c*a)/(c*U)=a/U ∧
    c*h-(c*a)*(c*b)/(c*U)=c*(h-a*b/U) := by
  dsimp only;have hc : properGauge ε p x≠0:=Real.exp_ne_zero _
  by_cases hu : U=0
  · simp [hu]
  constructor
  · field_simp;ring
  constructor
  · field_simp;ring
  · field_simp;ring

end
end Ericksen.Plane.Dilation
