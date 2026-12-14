import Ericksen.AngularStripPoleTraces
import Ericksen.MixedPhysicalExclusion

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Write a strip placement with two real arguments. Its values off the
open strip are immaterial for all interior derivatives. -/
def materialAngularValue (G : shellStrip → V) (s t : ℝ) : V := by
  classical
  exact if h : (s,t)∈shellStrip then G ⟨(s,t),h⟩ else 0

/-- Reading a chart on the open covering strip also identifies the ordinary
two-variable germ of its placement. -/
theorem material_angular_value_germ {G : shellStrip → V} (q : V) (U : Mat) (r : ℝ)
    (z : shellStrip) (F : V → V) (eq : G =ᶠ[𝓝 z] F ∘ materialShellMark q U r) :
    Function.uncurry (materialAngularValue G) =ᶠ[𝓝 z.val] fun w=>F (shellPoint q U r w.1 w.2) := by
  classical
  have near : ∀ᶠ w : shellStrip in 𝓝 z,materialAngularValue G w.val.1 w.val.2=F (shellPoint q U r w.val.1 w.val.2) :=
    eq.mono fun w h=>by simpa only [materialAngularValue,dif_pos w.property] using h
  have ambient:=(eventually_nhds_subtype_iff shellStrip z (fun w=>materialAngularValue G w.1 w.2=F (shellPoint q U r w.1 w.2))).mp near
  have op : IsOpen shellStrip:=isOpen_Ioo.prod isOpen_univ
  rwa [op.nhdsWithin_eq z.property] at ambient

/-- An observable with bounded differential on the actual chart images has
a common pair of polar traces. The constant is the product of the material
radius, the fixed stretch bound, and the bound for the observable. -/
theorem developed_observable_pole_traces {d : V} (pos : ∀ i,0<d i) (q : V) (U : Mat) {r : ℝ}
    (ort : U.transpose*U=1) (hr : 0<r) (G : shellStrip → V) (T : V → V) {M : ℝ} (pm : 0≤M)
    (charts : ∀ z,∃ f : BasedFrame d,f.chart.base.coords=materialShellMark q U r z ∧
      G =ᶠ[𝓝 z] placed f.chart ∘ materialShellMark q U r)
    (reg : ∀ z,DifferentiableAt ℝ T (G z) ∧ ‖fderiv ℝ T (G z)‖≤M) :
    ∃ C≥0,∃ N S : V,∀ z : shellStrip,dist (T (G z)) N≤C*z.val.1 ∧ dist (T (G z)) S≤C*(Real.pi-z.val.1) := by
  classical
  obtain ⟨k,pk,speed⟩:=marked_forward_derivative_bound pos
  let K : NNReal:=⟨M*(k*r),by positivity⟩
  let H:=fun s t=>T (materialAngularValue G s t)
  have rows (s t : ℝ) (hs : s∈Ioo 0 Real.pi) :
      DifferentiableAt ℝ (fun u=>H u t) s ∧ ‖deriv (fun u=>H u t) s‖≤K.val ∧
      DifferentiableAt ℝ (H s) t ∧ ‖deriv (H s) t‖≤K.val*Real.sin s := by
    let z : shellStrip := ⟨(s,t),hs,mem_univ _⟩
    obtain ⟨f,mark,germ⟩:=charts z
    have val : G z=f.point := germ.self_of_nhds.trans (congrArg (placed f.chart) mark.symm)
    have atG:=reg z;rw [val] at atG
    let x:=f.chart.base.coords
    let L:=r • Cartesian.linear U
    let B:=fun i=>L (polarDirections s t i)
    have bnd (i : Fin 3) : ‖B i‖≤r := by
      have sq:=sphere_row_dot (polar_directions_orthogonal U ort s t) i i
      have le : ‖U.mulVec (polarDirections s t i)‖≤1:=norm_le_of_squareSum_one (by simpa [squareSum,pow_two] using sq)
      change ‖r • Cartesian.linear U _‖≤r
      rw [norm_smul,Real.norm_of_nonneg hr.le,Cartesian.linear_apply];exact mul_le_mul_of_nonneg_left le hr.le |>.trans (by simp)
    have df:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
    have jac:=(atG.1.hasFDerivAt.comp x df.hasFDerivAt)
    let J:=(fderiv ℝ T f.point).comp (fderiv ℝ (placed f.chart) x)
    have bound (i : Fin 3) : ‖J (B i)‖≤K.val := by
      apply ((fderiv ℝ T f.point).le_opNorm _).trans
      exact mul_le_mul atG.2 ((speed f _).trans (mul_le_mul_of_nonneg_left (bnd i) pk.le)) (norm_nonneg _) pm
    have hit : x=q+L (polarDirections s t 0):=mark
    rw [hit] at jac
    have m:=jac.comp_hasDerivAt s ((L.hasFDerivAt.comp_hasDerivAt s (polar_meridian_jets s t).1).const_add q)
    have a:=jac.comp_hasDerivAt t ((L.hasFDerivAt.comp_hasDerivAt t (polar_azimuth_jets s t).1).const_add q)
    have same:=material_angular_value_germ q U r z _ germ
    have obs : (fun w : ℝ × ℝ=>H w.1 w.2) =ᶠ[𝓝 (s,t)] fun w=>T (placed f.chart (shellPoint q U r w.1 w.2)) :=
      same.mono fun _ e=>congrArg T e
    have mer : HasDerivAt (fun u=>H u t) (J (B 1)) s := m.congr_of_eventuallyEq
      ((continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds).eventually obs)
    have az : HasDerivAt (H s) (J (L (Real.sin s • polarDirections s t 2))) t := a.congr_of_eventuallyEq
      ((tendsto_const_nhds.prodMk_nhds continuousAt_id.tendsto).eventually obs)
    refine ⟨mer.differentiableAt,mer.deriv ▸ bound 1,az.differentiableAt,?_⟩
    rw [az.deriv,map_smul,map_smul,norm_smul,Real.norm_of_nonneg (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le,mul_comm]
    exact mul_le_mul_of_nonneg_right (bound 2) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le
  have mer (t) : LipschitzOnWith K (fun s=>H s t) (Ioo 0 Real.pi) :=
    (convex_Ioo ..).lipschitzOnWith_of_nnnorm_deriv_le (fun s hs=>(rows s t hs).1) (fun s hs=>(rows s t hs).2.1)
  have ang (s : ℝ) (hs : s∈Ioo 0 Real.pi) : LipschitzWith (⟨K.val*Real.sin s,mul_nonneg K.2 (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le⟩ : NNReal) (H s) :=
    lipschitzWith_of_nnnorm_deriv_le (fun t=>(rows s t hs).2.2.1) (fun t=>(rows s t hs).2.2.2)
  obtain ⟨N,S,est⟩:=angular_strip_pole_traces H K mer fun s hs φ ψ=> (ang s hs).dist_le_mul φ ψ
  exact ⟨K.val,K.2,N,S,fun z=>by simpa [H,materialAngularValue,dif_pos z.property] using est z.val.1 z.property.1 z.val.2⟩

end
end Ericksen.Plane.Dilation
