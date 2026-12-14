import Ericksen.MixedMetricDevelopment
import Ericksen.RadialPrincipalAlternative
import Ericksen.MaterialEnergyFrame

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- A nonzero constant multiple of an affine similarity cannot be a
Cartesian gradient on an open germ unless its rotation vanishes. -/
theorem gradient_similarity_spin_zero (Y : Generator 1) (Q : V → ℝ) (x : V) (a : ℝ)
    (nz : a≠0) (sm : ContDiffAt ℝ 2 Q x)
    (eq : ∀ᶠ y in 𝓝 x,∀ i : Fin 3,partialD i Q y=a*Y.field y i) : Y.spin=0 := by
  let e : Fin 3 → V:=basisVector
  have d (i j : Fin 3) : partialD i (partialD j Q) x=
      a*(e i j+Y.rotation (e i) j) := by
    have row : partialD j Q =ᶠ[𝓝 x] fun y=>a*Y.field y j:=eq.mono fun _ h=>h j
    have dj:=(ContinuousLinearMap.proj (R:=ℝ) j : V →L[ℝ] ℝ).hasFDerivAt.comp x (similarity_field_derivative Y x)
    change HasFDerivAt (fun y=>Y.field y j) _ x at dj
    change fderiv ℝ (partialD j Q) x (e i)=_
    rw [row.fderiv_eq,fderiv_const_mul dj.differentiableAt,dj.fderiv]
    simp [mul_add]
  have null (i j : Fin 3) : Y.rotation (e i) j=0 := by
    have sym:=commutes_on_scalar (fun _=>e i) (fun _=>e j) Q x sm (differentiableAt_const _) (differentiableAt_const _)
    have sw : partialD i (partialD j Q) x=partialD j (partialD i Q) x:=by
      simpa [e,partialD,along,bracket,sub_eq_zero] using sym
    rw [d,d] at sw
    have same:=mul_left_cancel₀ nz sw
    have base : e i j=e j i:=by simp [e,basisVector,eq_comm]
    have sk : Y.rotation (e i) j+Y.rotation (e j) i=0:=by
      simpa [e,dot,basisVector] using Y.skew (e i) (e j)
    linarith
  ext i;fin_cases i
  · exact null 1 2
  · exact null 2 0
  · exact null 0 1

/-- A principal mixed velocity on an open patch, at a nonzero velocity,
locks to a fixed positive eigenvalue. The squared-radius gradient would
then have a constant skew derivative, forcing the material spin to vanish. -/
theorem mixed_principal_spin_zero {d : V} {T : V → Mat} {G : V → V} (A : V → Mat)
    (Y : Generator 1) (p x : V) (pos : ∀ i,0<d i) (vel : Y.field x≠0)
    (spec : spectralGerm d T A x) (gram : T =ᶠ[𝓝 x] pullMetric G)
    (reg : ContDiffAt ℝ 2 G x) (eu : ∀ᶠ y in 𝓝 x,fderiv ℝ G y (Y.field y)=G y-p)
    (pr : ∀ᶠ y in 𝓝 x,∃ a : ℝ,(T y).mulVec (Y.field y)=a • Y.field y) : Y.spin=0 := by
  obtain ⟨i,fix⟩:=principal_velocity_label Y.field (similarity_field_derivative Y x).continuousAt spec vel pr
  apply gradient_similarity_spin_zero Y (fun z=>dot (G z-p) (G z-p)) x (2*d i) (mul_ne_zero (by norm_num) (pos i).ne') (squared_radius_regular G x p reg)
  filter_upwards [fix,gram,reg.eventually (by norm_num),eu] with y h g sm e
  intro j
  rw [mixed_radius_gradient p y Y (sm.differentiableAt (by decide)) e,←g,h,Pi.smul_apply,smul_eq_mul,mul_assoc]

/-- Every neighborhood of the mark contains a nonprincipal mixed velocity.
This holds even at the unique center and needs no scalar axial invariance,
dimension bound or simple-spectrum assumption. -/
theorem mixed_frequently_nonprincipal {d : V} {T : V → Mat} {G : V → V} (A : V → Mat)
    (Y : Generator 1) (p x : V) (pos : ∀ i,0<d i) (spin : Y.spin≠0)
    (spec : spectralGerm d T A x) (gram : T =ᶠ[𝓝 x] pullMetric G)
    (reg : ContDiffAt ℝ 2 G x) (eu : ∀ᶠ y in 𝓝 x,fderiv ℝ G y (Y.field y)=G y-p) :
    ∃ᶠ y in 𝓝 x,¬∃ a : ℝ,(T y).mulVec (Y.field y)=a • Y.field y := by
  rw [Filter.Frequently];push_neg
  intro pr
  obtain ⟨q,cq,uniq,_⟩:=Y.unique_center one_ne_zero
  have near:=(eventually_eventually_nhds.mpr spec).and ((eventually_eventually_nhds.mpr gram).and
    ((reg.eventually (by norm_num)).and ((eventually_eventually_nhds.mpr eu).and (eventually_eventually_nhds.mpr pr))))
  by_cases eq : x=q
  · subst q
    obtain ⟨z,h,off⟩:=((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[≠] x,y∈({x}ᶜ : Set V))).exists
    exact spin (mixed_principal_spin_zero A Y p z pos (fun e=>off (uniq z e)) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  · exact spin (mixed_principal_spin_zero A Y p x pos (fun e=>eq (uniq x e)) spec gram reg eu pr)

/-- The physical rotating ruler has a smooth eigenframe for its actual
pullback tensor on the based germ at positive fixed spectrum. -/
theorem mixed_material_spectral_germ {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) :
    ∃ A,spectralGerm d (pullMetric (placed f.chart)) A f.chart.base.coords := by
  obtain ⟨A,h⟩:=Meridian.based_material_spectral_germ f pos
  refine ⟨A,?_⟩
  filter_upwards [h,f.chart.openSource.mem_nhds f.chart.hasBase] with x s hx
  have df : DifferentiableAt ℝ (placed f.chart) x:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hx)).differentiableAt (by simp)
  exact ⟨s.1,by simpa [pullMetric,chartJac_eq df,Meridian.placementGram] using s.2.1,s.2.2⟩

end
end Ericksen.Plane.Dilation
