import Ericksen.NeoHookeanAnalyticReturn
import Ericksen.AxisSector
namespace Ericksen.Variable
open scoped ContDiff
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
noncomputable section

private theorem pow_analytic {f : V→ℝ} {x : V} (a : AnalyticAt ℝ f x) (p : 0<f x) (b : ℝ) :
    AnalyticAt ℝ (fun z=>f z^b) x := by
  apply (analyticAt_rexp.comp (((analyticAt_log p).comp a).mul (analyticAt_const (v:=b)))).congr
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds p)] with z hz
  rw [Real.rpow_def_of_pos hz]
  rfl

private theorem lift_cyl {r t z : V→ℝ} {x : V} (ar : AnalyticAt ℝ r x) (at' : AnalyticAt ℝ t x)
    (az : AnalyticAt ℝ z x) : AnalyticAt ℝ (fun v=>cyl (r v) (t v) (z v)) x := by
  apply analyticAt_pi_iff.mpr;intro i;fin_cases i
  · exact ar.mul ((Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp at')
  · exact ar.mul ((Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp at')
  · exact az

private theorem lift_sphere {r t z : V→ℝ} {x : V} (ar : AnalyticAt ℝ r x) (at' : AnalyticAt ℝ t x)
    (az : AnalyticAt ℝ z x) : AnalyticAt ℝ (fun v=>spherical (r v) (t v) (z v)) x := by
  apply analyticAt_pi_iff.mpr;intro i;fin_cases i
  · exact (ar.mul ((Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp at')).mul ((Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp az)
  · exact (ar.mul ((Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp at')).mul ((Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp az)
  · exact ar.mul ((Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp at')

/-- Both literal Table 11 maps are real analytic at each of their regular
parameter values, in all six rows and in either orientation of the sphere. -/
theorem family_analytic (f : Family) (x : V) (reg : f.regular x) :
    AnalyticAt ℝ f.source x ∧ AnalyticAt ℝ f.current x := by
  have e (i : Fin 3) : AnalyticAt ℝ (fun y : V=>y i) x:=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt _
  have divc {f : V→ℝ} (d : AnalyticAt ℝ f x) (c : ℝ) : AnalyticAt ℝ (fun y=>f y/c) x:=by simpa [div_eq_mul_inv] using d.mul (analyticAt_const (v:=c⁻¹))
  have cy:=lift_cyl (e 0) (e 1) (e 2)
  have root {F : V→ℝ} (a : AnalyticAt ℝ F x) (h : 0<F x) : AnalyticAt ℝ (fun v=>Real.sqrt (F v)) x:=by
    simpa only [Real.sqrt_eq_rpow] using pow_analytic a h (1/2)
  cases f with
  | affine L b H => exact ⟨analyticAt_id,((linear L).analyticAt x).add analyticAt_const⟩
  | planeCylinder α β γ d H =>
    exact ⟨analyticAt_id,lift_cyl (root ((analyticAt_const.mul (e 0)).add analyticAt_const) reg)
      (analyticAt_const.mul (e 1)) ((divc (e 2) _).add (analyticAt_const.mul (e 1)))⟩
  | cylinderPlane α β γ H =>
    refine ⟨cy,analyticAt_pi_iff.mpr fun i=>?_⟩;fin_cases i
    · exact divc (analyticAt_const.mul ((e 0).pow 2)) _
    · exact analyticAt_const.mul (e 1)
    · exact (divc (e 2) _).add (analyticAt_const.mul (e 1))
  | cylinderCylinder A C k d a b H =>
    exact ⟨cy,lift_cyl (root ((analyticAt_const.mul ((e 0).pow 2)).add analyticAt_const) reg.2)
      ((analyticAt_const.mul (e 1)).add (analyticAt_const.mul (e 2)))
      ((analyticAt_const.mul (e 1)).add (analyticAt_const.mul (e 2)))⟩
  | sphereSphere Q C H =>
    exact ⟨lift_sphere (e 0) (e 1) (e 2),((linear Q).analyticAt _).comp
      (lift_sphere (pow_analytic ((analyticAt_const.mul ((e 0).pow 3)).add analyticAt_const) reg.2.1 _) (e 1) (e 2))⟩
  | logCylinder A M K E R H P V' =>
    exact ⟨cy,lift_cyl (analyticAt_const.mul (e 0))
      ((analyticAt_const.mul (e 1)).add (analyticAt_const.mul ((analyticAt_log (div_pos reg P)).comp (f:=fun v : V=>v 0/R) (divc (e 0) R))))
      (analyticAt_const.mul (e 2))⟩

/-- Equality on a single open germ propagates in the same fixed poses on a
connected regular angular lift. Analyticity of the physical placement is
needed only on the image of this parameter set. -/
theorem regular_family_continuation (c : Chart) (f : Family) (g h : Motion) {T : Set V} {a : V}
    (ct : IsPreconnected T) (ha : a∈T) (reg : ∀ t∈T,f.regular t)
    (an : ∀ t∈T,AnalyticAt ℝ (placed c) (g.act (f.source t)))
    (seed : ∀ᶠ t in 𝓝 a,placed c (g.act (f.source t))=h.act (f.current t)) :
    ∀ t∈T,placed c (g.act (f.source t))=h.act (f.current t) := by
  have rigid (m : Motion) (x : V) : AnalyticAt ℝ m.act x:=((linear m.Q).analyticAt x).add analyticAt_const
  have left : AnalyticOnNhd ℝ (fun t=>placed c (g.act (f.source t))) T:=fun t ht=>(an t ht).comp (f:=fun v=>g.act (f.source v)) ((rigid g _).comp (f:=f.source) (family_analytic f t (reg t ht)).1)
  have right : AnalyticOnNhd ℝ (fun t=>h.act (f.current t)) T:=fun t ht=>(rigid h _).comp (f:=f.current) (family_analytic f t (reg t ht)).2
  exact fun _ ht=>left.eqOn_of_preconnected_of_eventuallyEq right ct ha seed ht

/-- The Cartesian twist map through an F3 axis, with either permitted
angular frequency. It is analytic throughout Cartesian space. -/
def twistedAxisMap (A k δ b : ℝ) (x : V) : V := ![
  Real.sqrt A*(Real.cos (δ*x 2)*x 0-k*Real.sin (δ*x 2)*x 1),
  Real.sqrt A*(Real.sin (δ*x 2)*x 0+k*Real.cos (δ*x 2)*x 1),b*x 2]

/-- Exact Cartesian extension on every nonnegative radius for both F3
frequencies. The formula also gives its actual value on the axis. -/
theorem twisted_axis_cartesian {A k : ℝ} (hA : 0<A) (hk : k=1 ∨ k= -1) (δ b : ℝ) :
    (∀ x,AnalyticAt ℝ (twistedAxisMap A k δ b) x) ∧ ∀ r : ℝ,0≤r → ∀ θ z : ℝ,
      twistedAxisMap A k δ b (cyl r θ z)=cyl (Real.sqrt (A*r^2)) (k*θ+δ*z) (b*z) := by
  constructor
  · intro x
    have pr (i : Fin 3):=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt x
    have angle : AnalyticAt ℝ (fun v : V=>δ*v 2) x:=analyticAt_const.mul (pr 2)
    have cs:=(Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp angle
    have sn:=(Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp angle
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact analyticAt_const.mul ((cs.mul (pr 0)).sub ((analyticAt_const.mul sn).mul (pr 1)))
    · exact analyticAt_const.mul ((sn.mul (pr 0)).add ((analyticAt_const.mul cs).mul (pr 1)))
    · exact analyticAt_const.mul (pr 2)
  · intro r hr θ z
    rw [Real.sqrt_mul hA.le,Real.sqrt_sq hr]
    rcases hk with rfl|rfl <;> ext i <;> fin_cases i <;>
      simp [twistedAxisMap,cyl,Real.cos_add,Real.sin_add] <;> ring

end
end Ericksen.Variable
