import Ericksen.PoleAxisRadialIsometry

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian
open scoped ContDiff

/-- The orthonormal target cylindrical frame on the cover, expressed without choosing an argument. -/
def poleCoverAxes (g : Motion) (x : V) : Mat :=
  let z:=g.undo (tubeLogPosition x)
  let c:=z 0/Real.exp (x 0);let s:=z 1/Real.exp (x 0)
  g.Q* !![c,-s,0;s,c,0;0,0,1]

/-- At every physical representative with positive radius, the angle-free frame
equals the actual posed polar frame. This uses the equality of the two axes. -/
theorem pole_cover_axes_at (g : Motion)
    (axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0})
    {x : V} {r θ h : ℝ} (pr : 0<r) (point : tubeLogPosition x=g.act (cyl r θ h)) :
    Real.exp (x 0)=r ∧ poleCoverAxes g x=posedPolarFrame g θ := by
  have sq:=pole_axis_undo_radius g axis x
  rw [point,g.undo_act,BlockStress.radius_cyl] at sq
  have eq:=(sq_eq_sq₀ (Real.exp_pos _).le pr.le).mp sq.symm
  refine ⟨eq,?_⟩
  simp [poleCoverAxes,point,g.undo_act,eq,cyl,posedPolarFrame,F3.rotation,pr.ne']

/-- Every component of the cover frame is analytic, with positive denominator exp(log-radius). -/
theorem pole_cover_axes_analytic (g : Motion) (i j : Fin 3) (x : V) :
    AnalyticAt ℝ (fun y=>poleCoverAxes g y i j) x := by
  let z:=fun y=>g.undo (tubeLogPosition y)
  have az : AnalyticAt ℝ z x:=((Cartesian.linear g.Q.transpose).analyticAt _).comp ((pole_log_position_analytic x).sub analyticAt_const)
  have coord (k : Fin 3):= ((ContinuousLinearMap.proj k : V→L[ℝ]ℝ).analyticAt _).comp az
  have ex : AnalyticAt ℝ (fun y : V=>Real.exp (y 0)) x:=(Real.contDiff_exp.contDiffAt (n:=ω)).analyticAt.comp ((ContinuousLinearMap.proj 0 : V→L[ℝ]ℝ).analyticAt x)
  have d (k : Fin 3) : AnalyticAt ℝ (fun y=>z y k/Real.exp (y 0)) x:=(coord k).div ex (Real.exp_pos _).ne'
  let R (y : V) : Mat:= !![z y 0/Real.exp (y 0),-(z y 1/Real.exp (y 0)),0;z y 1/Real.exp (y 0),z y 0/Real.exp (y 0),0;0,0,1]
  have a (i j : Fin 3) : AnalyticAt ℝ (fun y=>R y i j) x:=by
    fin_cases i <;> fin_cases j <;> first | exact d _ | exact (d _).neg | exact analyticAt_const
  exact Finset.univ.analyticAt_sum fun k _=>analyticAt_const.mul (a k j)

/-- The analytic Cartesian tensor represented by a single constant block in the moving frame. -/
def poleCoverTensor (g : Motion) (M : Mat) (x : V) : Mat := BlockStress.conjugate (poleCoverAxes g x) M

/-- Analyticity of the full tensor on the connected lifted domain. -/
theorem pole_cover_tensor_analytic (g : Motion) (M : Mat) (x : V) :
    AnalyticAt ℝ (fun y (i j : Fin 3)=>poleCoverTensor g M y i j) x := by
  apply analyticAt_pi_iff.mpr;intro i;apply analyticAt_pi_iff.mpr;intro j
  exact Finset.univ.analyticAt_sum fun k _=>(Finset.univ.analyticAt_sum fun l _=>
    (pole_cover_axes_analytic g i l x).mul (analyticAt_const (v:=M l k))).mul (pole_cover_axes_analytic g j k x)

/-- Once the centerline has been identified, a local polar tensor formula fixes
all nine analytic components of the limit everywhere on the angular cover. -/
theorem pole_cover_tensor_global (g : Motion) (M : Mat)
    (axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0})
    (B : V→Mat) (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (x o : V)
    (pr : 0<o 0) (base : g.act (F3.source o)=tubeLogPosition x)
    (germ : L =ᶠ[𝓝 x] fun y=>B (tubeLogPosition y))
    (formula : ∀ᶠ p in 𝓝 o,B (g.act (F3.source p))=BlockStress.conjugate (posedPolarFrame g (p 1)) M) :
    L=poleCoverTensor g M := by
  have mp : map (g.act ∘ F3.source) (𝓝 o)=𝓝 (tubeLogPosition x):=by rw [←Filter.map_map,F3.source_map_nhds _ pr,g.map_act,base]
  have localRep : ∀ᶠ b in 𝓝 (tubeLogPosition x),∃ p : V,0<p 0 ∧ b=g.act (F3.source p) ∧
      B b=BlockStress.conjugate (posedPolarFrame g (p 1)) M:=by
    rw [←mp,Filter.eventually_map]
    filter_upwards [formula,(continuous_apply (0:Fin 3)).continuousAt.eventually (Ioi_mem_nhds pr)] with p hp h
    exact ⟨p,h,rfl,hp⟩
  have equal : L =ᶠ[𝓝 x] poleCoverTensor g M:=by
    filter_upwards [germ,(pole_log_position_analytic x).continuousAt.eventually localRep] with y hy hz
    obtain ⟨p,hp,eq,b⟩:=hz
    exact hy.trans (b.trans (congrArg (fun Q=>BlockStress.conjugate Q M) (pole_cover_axes_at g axis hp eq).2.symm))
  funext y
  exact an.eqOn_of_preconnected_of_eventuallyEq (fun w _=>pole_cover_tensor_analytic g M w) isPreconnected_univ
    (show x∈univ from trivial) equal (show y∈univ from trivial)

/-- The limit therefore has exact one-turn return, even for a sequence that
winds through arbitrarily many distinct sheets before the limit is taken. -/
theorem pole_cover_tensor_return (g : Motion) (M : Mat) (x : V) (k : ℤ) :
    poleCoverTensor g M ![x 0,x 1+(k:ℝ)*(2*Real.pi),x 2]=poleCoverTensor g M x := by
  have pos : tubeLogPosition ![x 0,x 1+(k:ℝ)*(2*Real.pi),x 2]=tubeLogPosition x:=by
    simp [tubeLogPosition,cyl,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  simp [poleCoverTensor,poleCoverAxes,pos]

end
end Ericksen.Plane.Dilation
