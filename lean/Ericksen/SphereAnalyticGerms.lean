import Ericksen.IntrinsicSphereIndex
import Mathlib.Analysis.NormedSpace.Connected

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
open scoped ContDiff
open private Ericksen.Plane.radius_square from Ericksen.SphericalNormLaplacian

/-- Actual positivity and unit length of radial projection off the origin. -/
theorem radial_projection_unit {x : V} (nz : x≠0) :
    0<normRadius x ∧ dot ((normRadius x)⁻¹ • x) ((normRadius x)⁻¹ • x)=1 := by
  have pos : 0<normRadius x := Real.sqrt_pos.mpr (by
    have le : 0≤ dot x x := Finset.sum_nonneg fun _ _=>mul_self_nonneg _
    exact lt_of_le_of_ne le (fun h=>nz (dotProduct_self_eq_zero.mp h.symm)))
  refine ⟨pos,?_⟩
  change dotProduct (_ • x) (_ • x)=1
  rw [smul_dotProduct,dotProduct_smul]
  change (normRadius x)⁻¹*((normRadius x)⁻¹*dot x x)=1
  rw [←Ericksen.Plane.radius_square];field_simp [pos.ne',pow_two]

/-- A scalar analytic at every mark of the unit sphere either vanishes
everywhere on it or has a nontrivial relative germ at every mark. Analytic
continuation takes place on the connected punctured Cartesian space after radial projection. -/
theorem analytic_unit_sphere_identity (H : V → ℝ) (reg : ∀ y,dot y y=1 → AnalyticAt ℝ H y)
    {x : V} (sphere : dot x x=1) (flat : ∀ᶠ y in 𝓝 x,dot y y=1 → H y=0) :
    ∀ y,dot y y=1 → H y=0 := by
  let N:=fun y : V=>(normRadius y)⁻¹ • y
  have idN (y) (unit : dot y y=1) : N y=y := by simp [N,normRadius,unit]
  have an (y : V) (nz : y≠0) : AnalyticAt ℝ N y := by
    have h:=(radial_projection_unit nz).1
    exact ((director_radius_regular h ω).analyticAt.inv h.ne').smul analyticAt_id
  have nx : x≠0 := by rintro rfl; simp [dot] at sphere
  have near : (H ∘ N) =ᶠ[𝓝 x] fun _ => 0 := by
    have t : Tendsto N (𝓝 x) (𝓝 x):=by simpa only [idN x sphere] using (an x nx).continuousAt.tendsto
    filter_upwards [t.eventually flat,isOpen_ne.mem_nhds nx] with y h ny
    exact h (radial_projection_unit ny).2
  have rank : 1<Module.rank ℝ V:=by rw [rank_fin_fun];norm_num
  have conn : IsPreconnected {y : V | y≠0}:=(isConnected_compl_singleton_of_one_lt_rank rank 0).isPreconnected
  have extn : AnalyticOnNhd ℝ (H ∘ N) {y : V | y≠0}:=fun y ny=>(reg (N y) (radial_projection_unit ny).2).comp (an y ny)
  have eq:=extn.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=(0:ℝ))) conn nx near
  intro y hy
  have ny : y≠0 := by rintro rfl; simp [dot] at hy
  simpa only [Function.comp_apply,idN y hy] using eq ny

/-- Cartesian helicity is analytic wherever the director is analytic. -/
theorem director_helicity_analytic {e : V → V} {x : V} (ae : AnalyticAt ℝ e x) :
    AnalyticAt ℝ (directorHelicity e) x := by
  have aJ (i j : Fin 3) : AnalyticAt ℝ (fun y=>chartJac e y i j) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector j)).analyticAt _).comp (analyticAt_pi_iff.mp ae i).fderiv
  have curl : AnalyticAt ℝ (directorCurl e) x := by
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact (aJ 2 1).sub (aJ 1 2)
    · exact (aJ 0 2).sub (aJ 2 0)
    · exact (aJ 1 0).sub (aJ 0 1)
  exact Finset.univ.analyticAt_sum fun i _=>(analyticAt_pi_iff.mp ae i).mul (analyticAt_pi_iff.mp curl i)

end
end Ericksen.Plane.Dilation
