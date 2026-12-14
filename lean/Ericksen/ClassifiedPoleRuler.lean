import Ericksen.PoleScaleMatchedFields

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff

/-- The matched pole-distance ruler limit admits an actual aligned nonaffine
spiral at its base. A positive limiting bracket rules out affine agreement
by analytic uniqueness, using the two measured Gram matrices. -/
theorem classified_pole_ruler {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : ℕ→BasedFrame d) (δ : ℕ→ℝ) (pd : ∀ n,0<δ n) {r M : ℝ} (pr : 0<r) (T : V→RulerData)
    (jet : RulerJetLimit d r (fun n=>radiusRulers (g n) (δ n)) T) (mem0 : T 0∈boundedBasedData d M)
    (nz : brackets (T 0).1≠0) (u v : V) (nu : u≠0)
    (trans : ∀ z∈ball (0:V) r,fderiv ℝ (inverseProjection ∘ T) z v=u) :
    ∃ a : TranslationChartAt d T (ball (0:V) r) u v 0,Nonempty (AlignedCylinder a.frame.chart u v) := by
  let F:=inverseProjection ∘ T
  let B:=ball (0:V) r
  have at0 : (0:V)∈B:=mem_ball_self pr
  have pass:=jet.pass pr
  have fits:=radius_constraints_at_limit pos inj g pd pass
  have reg : AnalyticOnNhd ℝ F B:=fun z hz=>(inverseProjection.analyticAt _).comp (jet.analytic z hz)
  have det (z) (hz : z∈B) : (jac F z).det=1:=by rw [←measured_inverse_matrix (jet.law z hz)];exact (fits z hz).1
  have never (x) (hx : x∈B) (J : V→L[ℝ]V) (b : V) (aff : F =ᶠ[𝓝 x] fun z=>J z+b) : False:=by
    have all:=reg.eqOn_of_preconnected_of_eventuallyEq (fun y _=>(J.analyticAt y).add analyticAt_const)
      (convex_ball _ _).isPreconnected hx aff
    exact nz (affine_germ_brackets_zero (fun i=>(pos i).ne') inj (Filter.mem_of_superset (isOpen_ball.mem_nhds at0) (fun y hy=>
      ⟨jet.law y hy,(fits y hy).2.2.2.2.1⟩)) mem0.2.2.1 J b (all.eventuallyEq_of_mem (isOpen_ball.mem_nhds at0)))
  obtain ⟨c,mark,src,sub,inv,vol,jacob,forward⟩:=chart_of_analytic_inverse isOpen_ball F reg det at0
  let o := (c.place c.base).coords
  have mem : o∈c.target := c.mapsTo _ c.hasBase
  have str (z) (hz : z∈c.target) : spatialB c z=stateStrain d (T z) := by
    change gradient c.place (inverseCoord c z) * (gradient c.place (inverseCoord c z)).transpose=_
    rw [inv,jacob z hz]; change (jac F z).adjugate * _ = _
    rw [← measured_inverse_matrix (jet.law z (sub hz))]; rfl
  have st : spatialB c =ᶠ[𝓝 o] stateStrain d ∘ T := Filter.mem_of_superset (c.openTarget.mem_nhds mem) str
  have germs:=fun n=>(radius_ruler_mark (g n) (pd n) pos inj).2.2
  have finite:=fun n=>radius_ruler_pressures (g n) (pd n) pos inj
  obtain ⟨p,hp⟩:=pressure_at_ruler_limit germs jet.analytic jet.law pass (fun i j=>(strain_entries_analytic d i j).1)
    (fun n=>let ⟨p,_,hp,_⟩:=finite n;⟨p,hp⟩) (sub mem)
  obtain ⟨pp,hr⟩:=pressure_at_ruler_limit (B:=fun X=>(stateStrain d X).adjugate) germs jet.analytic jet.law pass (fun i j=>(strain_entries_analytic d i j).2)
    (fun n=>let ⟨_,pp,_,hp⟩:=finite n;⟨pp,hp⟩) (sub mem)
  have iso : isochoric c := ⟨c.source,c.openSource,c.hasBase,Subset.rfl,vol⟩
  have pair : ∀ᶠ z in 𝓝 o, tracePair (spatialB c z)=tracePair (diagonal d) := by
    filter_upwards [c.openTarget.mem_nhds mem] with z hz; rw [str z hz]; exact (congrArg tracePair (fits z (sub hz)).2.2.2.1).trans (BlockStress.pair_conj _ _ (fits z (sub hz)).2.2.1)
  have inc := incompressible_of_fixed_pair_pressures c iso pair (pressure_of_stress_germ st hp)
    (pressure_of_stress_germ (st.mono (fun _ e => congrArg Matrix.adjugate e)) hr)
  let U := fun z => stateAxes d (T z)
  have frame : ∀ᶠ z in 𝓝 o, (U z).det=1 ∧ (U z).transpose*U z=1 ∧ spatialB c z=BlockStress.conjugate (U z) (diagonal d) ∧
      ∀ i j,ContDiffAt ℝ ∞ (fun w => U w i j) z := by
    filter_upwards [c.openTarget.mem_nhds mem] with z hz
    have a:=(fits z (sub hz)).2.1
    have b:=(fits z (sub hz)).2.2.1
    have e:=(fits z (sub hz)).2.2.2.1
    exact ⟨a,b,(str _ hz).trans e,fun i j => ((state_axes_analytic d i j _ trivial).comp (jet.analytic _ (sub hz))).contDiffAt⟩
  let a : BasedFrame d := ⟨c,inc,U,frame⟩
  have push (z) (hz : z∈c.target) : fderiv ℝ (inverseCoord c) z v=u := by rw [inv]; exact trans z (sub hz)
  suffices chart : Nonempty (TranslationChartAt d T B u v 0) by
    obtain ⟨ret⟩:=chart;exact ⟨ret,physical_aligned_cylinder ret nu⟩
  refine ⟨⟨a,mark,src,sub,inv,rfl,forward,vol,str,push,?_,?_⟩⟩
  · intro x hx; let z := placed c x; have hz := c.mapsTo _ hx
    have back : inverseCoord c z=x := congrArg Material.coords (c.leftInv _ hx)
    have eq : placed c ∘ inverseCoord c =ᶠ[𝓝 z] id := Filter.mem_of_superset (c.openTarget.mem_nhds hz)
      fun w hw => congrArg Current.coords (c.rightInv w hw)
    have di := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)).differentiableAt (by simp)
    have df := (forward x hx).differentiableAt
    have h := fderiv_comp (f := inverseCoord c) (g := placed c) z (back.symm ▸ df) di
    rw [eq.fderiv_eq,fderiv_id,back] at h
    change fderiv ℝ (placed c) x u=v
    rw [← push z hz]; exact DFunLike.congr_fun h.symm v
  · intro x hx L b aff
    obtain ⟨J,k,iv⟩ := inverse_affine_of_forward c hx aff
    rw [inv] at iv
    exact never _ (sub (c.mapsTo _ hx)) J k iv

end
end Ericksen.Plane.Dilation
