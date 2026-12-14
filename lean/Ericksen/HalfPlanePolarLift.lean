import Ericksen.PolarRayIntegral

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Matrix

/-- A nonvanishing real analytic complex field on the open half-plane
admits one real analytic logarithm on the entire domain. Log-radius
coordinates identify this domain with the plane used for the ray integral. -/
theorem half_plane_analytic_log {F : P → ℂ}
    (an : AnalyticOnNhd ℝ F {q | 0<q 0}) (off : ∀ q,0<q 0 → F q≠0) :
    ∃ L : P → ℂ,AnalyticOnNhd ℝ L {q | 0<q 0} ∧ ∀ q,0<q 0 → Complex.exp (L q)=F q := by
  let a (x : P) : P := ![Real.exp (x 0),x 1]
  let b (x : P) : P := ![Real.log (x 0),x 1]
  have co (i : Fin 2) (x : P) := (ContinuousLinearMap.proj i : P →L[ℝ] ℝ).analyticAt x
  have aa (x) : AnalyticAt ℝ a x := by
    apply AnalyticAt.pi; intro i; fin_cases i
    · exact analyticAt_rexp.comp (co 0 x)
    · exact co 1 x
  have ab (x : P) (h : 0<x 0) : AnalyticAt ℝ b x := by
    apply AnalyticAt.pi; intro i; fin_cases i
    · exact (analyticAt_log h).comp (f:=fun y : P => y 0) (co 0 x)
    · exact co 1 x
  have aaF (x : P) : AnalyticAt ℝ (F ∘ a) x := (an _ (Real.exp_pos _)).comp (aa x)
  obtain ⟨L,ct,lift⟩ := plane_continuous_ray_log
    (contDiff_iff_contDiffAt.mpr fun x => (aaF x).contDiffAt) (fun x => off _ (Real.exp_pos (x 0)))
  refine ⟨L ∘ b,fun x hx => ?_,fun x hx => ?_⟩
  · exact (analyticAt_continuous_log (aaF (b x)) ct.continuousAt (Eventually.of_forall lift)).comp (ab x hx)
  · have iden : a (b x)=x := by ext i; fin_cases i <;> simp [a,b,Real.exp_log hx]
    exact (lift (b x)).trans (congrArg F iden)

/-- Analytic cylindrical coordinates of an actual analytic Cartesian
meridian, including one globally lifted real angle and positive target radius.
The transverse coordinates need only avoid their common zero. -/
theorem half_plane_cartesian_polar {F : P → V} (an : AnalyticOnNhd ℝ F {q | 0<q 0})
    (off : ∀ q,0<q 0 → (F q 0≠0 ∨ F q 1≠0)) :
    ∃ R θ Z : P → ℝ,AnalyticOnNhd ℝ R {q | 0<q 0} ∧ AnalyticOnNhd ℝ θ {q | 0<q 0} ∧
      AnalyticOnNhd ℝ Z {q | 0<q 0} ∧ ∀ q,0<q 0 → 0<R q ∧ F q=cyl (R q) (θ q) (Z q) := by
  let C (q : P) : ℂ := (F q 0 : ℂ)+(F q 1 : ℂ)*Complex.I
  have coord (i : Fin 3) (q : P) (hq : 0<q 0) :=
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt (F q) |>.comp (an q hq)
  have ac : AnalyticOnNhd ℝ C {q | 0<q 0} := by
    intro q hq
    exact ((Complex.ofRealCLM.analyticAt _).comp (coord 0 q hq)).add
      (((Complex.ofRealCLM.analyticAt _).comp (coord 1 q hq)).mul analyticAt_const)
  have nz (q : P) (hq : 0<q 0) : C q≠0 := by
    intro h
    rcases off q hq with n|n
    · exact n (by simpa [C] using congrArg Complex.re h)
    · exact n (by simpa [C] using congrArg Complex.im h)
  obtain ⟨L,reg,lift⟩ := half_plane_analytic_log ac nz
  refine ⟨fun q => Real.exp (L q).re,fun q => (L q).im,fun q => F q 2,?_,?_,coord 2,?_⟩
  · exact fun q h => analyticAt_rexp.comp ((Complex.reCLM.analyticAt _).comp (reg q h))
  · exact fun q h => (Complex.imCLM.analyticAt _).comp (reg q h)
  · intro q hq
    refine ⟨Real.exp_pos _,?_⟩
    ext i; fin_cases i
    · simpa [C,cyl,Complex.exp_re] using (congrArg Complex.re (lift q hq)).symm
    · simpa [C,cyl,Complex.exp_im] using (congrArg Complex.im (lift q hq)).symm
    · rfl

end
end Ericksen.Plane.CylinderModes
