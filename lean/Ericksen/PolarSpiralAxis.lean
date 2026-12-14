import Ericksen.BracketZoomSelection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian
open scoped ContDiff

/-- The physical cylindrical parametrization, including its zero-radius values,
is analytic as a function of the unrestricted real polar parameters. -/
theorem bracket_polar_analytic (g : Motion) (q : V) : AnalyticAt ℝ (g.act ∘ F3.source) q := by
  have coord (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt q
  have pol : AnalyticAt ℝ F3.source q:=by
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact (coord 0).mul ((Real.contDiff_cos.contDiffAt (n:=ω)).analyticAt.comp (coord 1))
    · exact (coord 0).mul ((Real.contDiff_sin.contDiffAt (n:=ω)).analyticAt.comp (coord 1))
    · exact coord 2
  exact (((Cartesian.linear g.Q).analyticAt _).add analyticAt_const).comp pol

/-- Entries of a constant tensor in a rotating cylindrical frame depend
analytically on the real angle, including under a fixed rigid Cartesian pose. -/
theorem posed_block_analytic (g : Motion) (M : Mat) (q : V) (i j : Fin 3) :
    AnalyticAt ℝ (fun v : V=>BlockStress.conjugate (posedPolarFrame g (v 1)) M i j) q := by
  have arg:=(ContinuousLinearMap.proj (1:Fin 3) : V →L[ℝ] ℝ).analyticAt q
  have rot (i j : Fin 3) : AnalyticAt ℝ (fun v : V=>F3.rotation (v 1) i j) q:=by
    fin_cases i <;> fin_cases j <;> first | exact ((Real.contDiff_cos.contDiffAt (n:=ω)).analyticAt.comp arg) | exact ((Real.contDiff_sin.contDiffAt (n:=ω)).analyticAt.comp arg).neg | exact (Real.contDiff_sin.contDiffAt (n:=ω)).analyticAt.comp arg | exact analyticAt_const
  have pose (i j : Fin 3) : AnalyticAt ℝ (fun v : V=>posedPolarFrame g (v 1) i j) q:=
    Finset.univ.analyticAt_sum fun k _=>analyticAt_const.mul (rot k j)
  exact Finset.univ.analyticAt_sum fun k _=>
    (Finset.univ.analyticAt_sum fun a _=>(pose i a).mul (analyticAt_const (v:=M a k))).mul (pose j k)

/-- An analytic identity in the positive-radius polar parameters continues to all
angles and heights. Continuity at a single point of the axis then forces every
angular reading to be identical. -/
theorem polar_axis_reading_constant (g : Motion) (F : V→ℝ) (H : ℝ→ℝ) (q : V) (reg : 0<q 0) (height : ℝ)
    (an : ∀ p : V,0<p 0 → AnalyticAt ℝ F (g.act (F3.source p)))
    (ha : ∀ p : V,AnalyticAt ℝ (fun v : V=>H (v 1)) p)
    (ct : ContinuousAt F (g.act (cyl 0 0 height)))
    (agree : (F ∘ g.act ∘ F3.source) =ᶠ[𝓝 q] fun v=>H (v 1)) :
    ∀ θ,F (g.act (cyl 0 0 height))=H θ := by
  let U:= {x : V | 0<x 0}
  have cx : Convex ℝ U:=convex_halfSpace_gt (f:=fun y : V=>y 0) ⟨fun _ _=>rfl,fun _ _=>rfl⟩ 0
  have all : EqOn (F ∘ g.act ∘ F3.source) (fun v=>H (v 1)) U:=
    (show AnalyticOnNhd ℝ _ U from fun x hx=>(an x hx).comp (f:=g.act ∘ F3.source) (bracket_polar_analytic g x)).eqOn_of_preconnected_of_eventuallyEq
      (fun x _=>ha x) cx.isPreconnected reg agree
  intro θ
  have eq : (fun r : ℝ=>F (g.act (cyl r θ height))) =ᶠ[𝓝[>] (0:ℝ)] fun _=>H θ:=
    by filter_upwards [self_mem_nhdsWithin] with r hr;exact all (x:=![r,θ,height]) hr
  have zero : g.act (cyl 0 θ height)=g.act (cyl 0 0 height):=by simp [cyl]
  have path : ContinuousAt (fun r : ℝ=>g.act (cyl r θ height)) 0:=(g.act_deriv _).continuousAt.comp (cylindrical_path_rates 0 θ height).1.continuousAt
  rw [←zero] at ct ⊢
  exact tendsto_nhds_unique ((ct.comp (f:=fun r=>g.act (cyl r θ height)) path).tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' eq.symm)

/-- The quarter-turn test for a symmetric planar block: a quarter turn swaps the
two diagonal entries and negates the shear. A surrounding Cartesian pose cancels. -/
theorem polar_quarter_turn (g : Motion) (M : Mat) (sym : M 1 0=M 0 1)
    (same : BlockStress.conjugate (posedPolarFrame g 0) M=BlockStress.conjugate (posedPolarFrame g (Real.pi/2)) M) :
    M 0 0=M 1 1 ∧ M 0 1=0 := by
  let T:=F3.rotation (Real.pi/2)
  have peel (θ : ℝ) : g.Q.transpose*(BlockStress.conjugate (posedPolarFrame g θ) M)*g.Q=BlockStress.conjugate (F3.rotation θ) M:=by
    simp only [posedPolarFrame,BlockStress.conjugate,transpose_mul,Matrix.mul_assoc,g.orthogonal,mul_one]
    rw [←Matrix.mul_assoc g.Q.transpose g.Q,g.orthogonal,one_mul]
  have eq:=congrArg (fun B : Mat=>g.Q.transpose*B*g.Q) same
  dsimp only at eq;rw [peel,peel] at eq
  have a:=congrArg (fun B : Mat=>B 0 0) eq
  have b:=congrArg (fun B : Mat=>B 0 1) eq
  simp [BlockStress.conjugate,F3.rotation,Matrix.mul_apply,Fin.sum_univ_three] at a b
  simp [vecMul,dotProduct,Fin.sum_univ_three] at a b
  exact ⟨a,by linarith⟩

end
end Ericksen.Plane.Dilation
