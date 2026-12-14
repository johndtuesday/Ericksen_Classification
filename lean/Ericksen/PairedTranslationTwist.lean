import Ericksen.FixedSpatialDirection

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility OrbitPair Tilt

private theorem spatial_at_source (c : Chart) {x : V} (hx : x∈c.source) :
    spatialB c (placed c x)=jac (placed c) x*(jac (placed c) x).transpose := by
  have back : inverseCoord c (placed c x)=x := congrArg Material.coords (c.leftInv _ hx)
  change gradient c.place (inverseCoord c (placed c x)) * (gradient c.place (inverseCoord c (placed c x))).transpose=_
  rw [back]; rfl

/-- An affine placement germ has a locally constant spatial strain on the
actual target neighborhood. -/
theorem affine_spatial_strain_constant (c : Chart) (aff : affinePositive c) :
    ∃ M : Mat,spatialB c =ᶠ[𝓝 (placed c c.base.coords)] fun _=>M := by
  obtain ⟨L,b,_,N,op,base,_,law⟩ := aff
  have near : placed c =ᶠ[𝓝 c.base.coords] fun x=>(linear L) x+b :=
    Filter.mem_of_superset (op.mem_nhds base) (fun y hy=>by simpa only [linear_apply] using law y hy)
  refine ⟨L*L.transpose,?_⟩
  rw [←show map (placed c) (𝓝 c.base.coords)=𝓝 (placed c c.base.coords) from F3.place_map_nhds c c.hasBase]
  change ∀ᶠ x in 𝓝 c.base.coords,spatialB c (placed c x)=_
  filter_upwards [eventually_eventually_nhds.mpr near,c.openSource.mem_nhds c.hasBase] with x eq hx
  change placed c =ᶠ[𝓝 x] (fun y=>(linear L) y+b) at eq
  have df : fderiv ℝ (placed c) x=linear L := eq.fderiv_eq.trans ((linear L).hasFDerivAt.add_const b).fderiv
  have mat : jac (placed c) x=L := by ext i j; simp [jac,df,linear_apply,mulVec,dotProduct,basisVector]
  rw [spatial_at_source c hx,mat]

/-- The two material trace invariants on any based frame have the prescribed
constant values in a neighborhood of its actual source mark. -/
theorem based_material_trace_pair {d : V} (f : BasedFrame d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,tracePair (pullMetric (placed f.chart) x)=tracePair (diagonal d) := by
  let c := f.chart
  have cf := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt
  filter_upwards [cf.tendsto.eventually f.frame,c.openSource.mem_nhds c.hasBase] with x sp hx
  have df : DifferentiableAt ℝ (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  change tracePair (pullMetric (placed c) x)=_
  rw [pullMetric,chartJac_eq df,gram_pair_swap,←spatial_at_source c hx]
  have eq : spatialB c (placed c x)=BlockStress.conjugate (f.axes (placed c x)) (diagonal d) := sp.2.2.1
  rw [eq]; exact BlockStress.pair_conj (f.axes (placed c x)) (diagonal d) sp.2.1

/-- A pair of nonzero matched translations forces at least one principal
twist to vanish at the original mark. Only incompressibility and the
simple fixed spectrum in the based frame are used. -/
theorem paired_translations_zero_twist {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    (u v : V) (nu : u≠0) (nv : v≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x u=v) :
    ∃ i,principalTwist f.axes i f.point=0 := by
  classical
  by_contra! all
  let c := f.chart
  let F := placed c
  let k := tracePair (diagonal d)
  have pair := based_material_trace_pair f
  have equal : (![k 0,k 1]:P)=k := by ext i; fin_cases i <;> rfl
  have spec : spectralGerm d (spatialB c) f.axes f.point := f.frame.mono fun _ h=>h.2
  have nt : ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y≠0 := Filter.eventually_all.mpr
    (fun i=>(principalTwist_continuousAt spec.self_of_nhds.2.2 i).eventually_ne (all i))
  have cf : Tendsto F (𝓝 c.base.coords) (𝓝 f.point) :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt.tendsto
  have eigen : ∀ᶠ y in 𝓝 f.point,(spatialB c y).mulVec v=(dot v v/dot u u) • v := by
    rw [←show map F (𝓝 c.base.coords)=𝓝 f.point from F3.place_map_nhds c c.hasBase]
    change ∀ᶠ x in 𝓝 c.base.coords,_
    filter_upwards [rebase_incompressible c f.inc pair,eventually_eventually_nhds.mpr pair,
      eventually_eventually_nhds.mpr push,c.openSource.mem_nhds c.hasBase,cf.eventually nt,
      cf.eventually (eventually_eventually_nhds.mpr spec)] with x ri fixed tr hx tw frameAt
    apply spatial_translation_eigen c hx nu tr.self_of_nhds
    by_contra bad
    have af := nonprincipal_translation_affine (c.rebase x hx) (ri hx) u v (k 0) (k 1) nu nv tr
      (by simpa only [equal] using fixed) bad
    obtain ⟨M,localM⟩ := affine_spatial_strain_constant _ af
    exact tw 0 (constant_strain_zero_twists inj frameAt localM 0)
  obtain ⟨i,_,zero⟩ := fixed_eigenvector_zero_twist inj spec nv eigen
  exact all i zero

end
end Ericksen.Plane.CylinderModes
