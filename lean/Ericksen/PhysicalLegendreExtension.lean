import Ericksen.AnalyticAngularContinuation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix Meridian

/-- The explicit scalar continuation of a forced degree-two Legendre germ. -/
def legendreExtension (C A B t : ℝ) := C/6+A*angularQuadratic t+B*angularLogMode t

/-- The polynomial and logarithmic modes define a real analytic scalar
on the entire open interval, for arbitrary real coefficients and forcing. -/
theorem legendre_extension_analytic (C A B : ℝ) : AnalyticOnNhd ℝ (legendreExtension C A B) (Ioo (-1:ℝ) 1) := by
  intro t ht
  have p : AnalyticAt ℝ angularQuadratic t := (analyticAt_const.mul (analyticAt_id.pow 2)).sub analyticAt_const
  have left : AnalyticAt ℝ (fun s : ℝ => Real.log (1+s)) t :=
    (analyticAt_log (show 0<1+t by linarith only [ht.1])).comp (analyticAt_const.add analyticAt_id)
  have right : AnalyticAt ℝ (fun s : ℝ => Real.log (1-s)) t :=
    (analyticAt_log (sub_pos.mpr ht.2)).comp (analyticAt_const.sub analyticAt_id)
  have q : AnalyticAt ℝ angularLogMode t := (p.mul (left.sub right)).sub (analyticAt_const.mul analyticAt_id)
  exact (analyticAt_const.add (analyticAt_const.mul p)).add (analyticAt_const.mul q)

/-- Physical forcing on one open germ fixes both homogeneous Legendre
coefficients. The Wronskian is inverted without dividing by either mode. -/
theorem local_legendre_representation {N : ℝ → ℝ} {u C : ℝ} (hu : u∈Ioo (-1:ℝ) 1)
    (sm : ContDiffAt ℝ 2 N u) (eq : angularNormOperator N =ᶠ[𝓝 u] fun _ => C) :
    ∃ A B : ℝ,N =ᶠ[𝓝 u] legendreExtension C A B := by
  let f := fun x => N x-C/6
  let W := fun x => (1-x^2)*deriv N x
  obtain ⟨U,V,p,q,det⟩ := angular_fundamental_fluxes
  have data : ∀ᶠ t in 𝓝 u,HasDerivAt f (W t/(1-t^2)) t ∧ HasDerivAt W (-6*f t) t := by
    filter_upwards [sm.eventually (by norm_num),isOpen_Ioo.mem_nhds hu,eq] with t st ht val
    have w : 0<1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith only [ht.1])]
    have dn := (st.differentiableAt (by norm_num)).hasDerivAt
    have dd : DifferentiableAt ℝ (deriv N) t :=
      ((st.fderiv_right (m:=1) (by norm_num)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt le_rfl
    have wd : DifferentiableAt ℝ W t := (((hasDerivAt_id' t).pow 2).const_sub 1).differentiableAt.mul dd
    refine ⟨by simpa [W,w.ne',f] using dn.sub_const (C/6),?_⟩
    change 6*N t+deriv W t=C at val
    exact (show deriv W t= -6*f t by dsimp [f]; linarith only [val]) ▸ wd.hasDerivAt
  have wronskian (P L : ℝ → ℝ) (sol : angularNormMode P L) :
      (fun t => f t*L t-P t*W t) =ᶠ[𝓝 u] fun _ => f u*L u-P u*W u := by
    apply stationary_longitude_germ
    filter_upwards [data,isOpen_Ioo.mem_nhds hu] with t h ht
    obtain ⟨dP,dL⟩ := sol t ht
    have z : HasDerivAt (fun s => f s*L s-P s*W s) 0 t := by
      convert (h.1.mul dL).sub (dP.mul h.2) using 1; ring
    apply z.hasFDerivAt.congr_fderiv; ext; simp
  let A := f u*V u-angularLogMode u*W u
  let B := f u*U u-angularQuadratic u*W u
  refine ⟨A/8,-B/8,?_⟩
  filter_upwards [wronskian angularLogMode V q,wronskian angularQuadratic U p] with t a b
  change f t*V t-angularLogMode t*W t=A at a
  change f t*U t-angularQuadratic t*W t=B at b
  unfold legendreExtension
  dsimp [f] at a b
  linear_combination (angularQuadratic t/8)*a-(angularLogMode t/8)*b-((N t-C/6)/8)*(det t)

/-- One normalized real mark at an interior unit-meridian point has a
unique analytic continuation of its squared-norm reading across the
open angular interval. Positivity and endpoint bounds of that continuation
are additional geometric questions. -/
theorem physical_norm_analytic_extension {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (m : RealizedMeridianMark d G k (unitMeridian u)) :
    ∃ C A B : ℝ, let N := legendreExtension C A B
      AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1) ∧ N =ᶠ[𝓝 u] meridianNormProfile G ∧
      ∀ H : ℝ → ℝ,AnalyticOnNhd ℝ H (Ioo (-1:ℝ) 1) → H =ᶠ[𝓝 u] meridianNormProfile G →
        EqOn H N (Ioo (-1:ℝ) 1) := by
  obtain ⟨v,hr,hv,val⟩ := off_axis_spherical_parameters _ m.offAxis
  have sm := (physical_mark_produces_chart (realized_angular_mark m v hr hv val).some hu).1
  obtain ⟨C,eq⟩ := (one_meridian_angular_equations hu m).1
  obtain ⟨A,B,h⟩ := local_legendre_representation hu sm eq
  exact ⟨C,A,B,legendre_extension_analytic C A B,h.symm,fun H reg same =>
    reg.eqOn_of_preconnected_of_eventuallyEq (legendre_extension_analytic C A B) isPreconnected_Ioo hu (same.trans h)⟩

end
end Ericksen.Plane
