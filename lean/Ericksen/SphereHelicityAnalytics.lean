import Ericksen.SphereHelicityChart

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
open scoped ContDiff

/-- Analytic angular frame readings, also at the formal coordinate poles. -/
theorem director_angular_frame_analytic (U : Mat) (i : Fin 3) (z : ℝ×ℝ) :
    AnalyticAt ℝ (shellUnitRow U i) z := by
  apply ((Cartesian.linear U).analyticAt _).comp
  apply analyticAt_pi_iff.mpr;intro j
  have s1:=(Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp (analyticAt_fst : AnalyticAt ℝ Prod.fst z)
  have s2:=(Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp (analyticAt_snd : AnalyticAt ℝ Prod.snd z)
  have c1:=(Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp (analyticAt_fst : AnalyticAt ℝ Prod.fst z)
  have c2:=(Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp (analyticAt_snd : AnalyticAt ℝ Prod.snd z)
  fin_cases i <;> fin_cases j <;> simp [polarDirections]
  all_goals first | exact s1.mul c2 | exact s1.mul s2 | exact c1.mul c2 | exact c1.mul s2 | exact c1 | exact c2 | exact s1.neg | exact s2.neg | exact analyticAt_const

/-- The nonlinear velocity, helicity and transport multiplier restricted to
the shell are analytic from analyticity of the Cartesian director alone. -/
theorem director_angular_analytic_data (e : V → V) (U : Mat) (ω₀ : ℝ) (z : ℝ×ℝ)
    (ae : AnalyticAt ℝ e (regularShellMark 0 U z)) :
    let S:=regularShellMark 0 U
    AnalyticAt ℝ (angularQuotientFlux e 0 U ω₀) z ∧ AnalyticAt ℝ (directorHelicity e ∘ S) z ∧
    AnalyticAt ℝ (fun w=>Real.sin w.1*(dot (S w) (e (S w))-2*vectorDiv e (S w))) z := by
  intro S
  have shell : S=shellUnitRow U 0:=by funext w;simp [S,regularShellMark,shellPoint,shellUnitRow]
  have aS : AnalyticAt ℝ S z:=shell ▸ director_angular_frame_analytic U 0 z
  have si:=(Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp (analyticAt_fst : AnalyticAt ℝ Prod.fst z)
  have pair {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {f g : D → V} {p : D}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) : AnalyticAt ℝ (fun y=>dot (f y) (g y)) p:=
    Finset.univ.analyticAt_sum fun i _=>((analyticAt_pi_iff.mp hf i).mul (analyticAt_pi_iff.mp hg i))
  have aJ (i j : Fin 3) : AnalyticAt ℝ (fun y=>chartJac e y i j) (S z):=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector j)).analyticAt _).comp (analyticAt_pi_iff.mp ae i).fderiv
  have curl : AnalyticAt ℝ (directorCurl e) (S z):=by
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact (aJ 2 1).sub (aJ 1 2)
    · exact (aJ 0 2).sub (aJ 2 0)
    · exact (aJ 1 0).sub (aJ 0 1)
  have div : AnalyticAt ℝ (vectorDiv e) (S z):=Finset.univ.analyticAt_sum fun i _=>aJ i i
  have proj (i : Fin 3) : AnalyticAt ℝ (fun w=>dot (shellUnitRow U i w) (e (S w))) z :=pair (D:=ℝ×ℝ) (f:=shellUnitRow U i) (g:=e ∘ S) (director_angular_frame_analytic U i z) (ae.comp aS)
  refine ⟨(si.mul (proj 1)).prod ((proj 2).sub ((analyticAt_const.mul si).mul (proj 0))),?_,?_⟩
  · exact (pair (D:=V) (f:=e) (g:=directorCurl e) ae curl).comp aS
  · exact si.mul ((pair (D:=ℝ×ℝ) (f:=S) (g:=e ∘ S) aS (ae.comp aS)).sub (analyticAt_const.mul (div.comp aS)))

end
end Ericksen.Plane.Dilation
