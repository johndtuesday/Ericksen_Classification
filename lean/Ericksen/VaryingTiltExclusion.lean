import Ericksen.CommutingPairRigidity
import Ericksen.MeasuredVaryingTilt
import Ericksen.DenseEquilibrium

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame Compatibility Tilt
open scoped ContDiff

/-- Fixed material traces and the two physical trial pressures allow the
original universal equilibrium predicate to be rebased throughout a neighborhood. -/
theorem rebase_incompressible (c : Chart) (inc : incompressible c) {k : Pair}
    (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=k) :
    ∀ᶠ x in 𝓝 c.base.coords,∀ hx : x∈c.source,incompressible (c.rebase x hx) := by
  let f := placed c; let g := inverseCoord c; let o := c.base.coords
  have src := c.hasBase; have tgt := c.mapsTo o src
  have left (x) (hx : x∈c.source) : g (f x)=x := congrArg Material.coords (c.leftInv _ hx)
  have back : Tendsto g (𝓝 (f o)) (𝓝 o) := by
    have st : ContinuousAt g (f o) := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds tgt)).continuousAt
    simpa only [left o src] using st.tendsto
  have forward : ContinuousAt f o := (c.smooth.contDiffAt (c.openSource.mem_nhds src)).continuousAt
  have spatial : ∀ᶠ y in 𝓝 (f o),tracePair (spatialB c y)=k := by
    filter_upwards [back.eventually fixed,c.openTarget.mem_nhds tgt] with y eq hy
    have mem := c.inverseMapsTo y hy
    have df : DifferentiableAt ℝ f (g y) := (c.smooth.contDiffAt (c.openSource.mem_nhds mem)).differentiableAt (by simp)
    change tracePair ((chartJac f (g y)).transpose*chartJac f (g y))=k at eq
    rw [chartJac_eq df,gram_pair_swap] at eq; exact eq
  obtain ⟨p,q,hp,hq⟩ := Spectrum.linear_pressures c inc
  obtain ⟨N,op,m,sub,det⟩ := inc.1
  filter_upwards [op.mem_nhds m,forward.tendsto.eventually (eventually_eventually_nhds.mpr spatial),
    forward.tendsto.eventually (eventually_eventually_nhds.mpr hp),
    forward.tendsto.eventually (eventually_eventually_nhds.mpr hq)] with x hxn fx px qx
  intro hx
  exact incompressible_of_fixed_pair_pressures (c.rebase x hx) ⟨N,op,hxn,sub,det⟩ fx px qx

private theorem shear_diff (c : Chart) (v : V) {x : V} (hx : x∈c.source) :
    DifferentiableAt ℝ (translationShear (placed c) (basisVector 2) v) x := by
  have df : DifferentiableAt ℝ (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  exact (((axisForm v).differentiableAt.comp x df).sub ((axisForm (basisVector 2)).differentiableAt.const_mul _))

/-- A nonzero measured shear is incompatible with a principal axial direction. -/
theorem nonprincipal_of_measured_tilt (c : Chart) (v : V) (θ τ : V → ℝ) {x : V} (hx : x∈c.source)
    (push : fderiv ℝ (placed c) x (basisVector 2)=v) (nz : τ x≠0)
    (grad : ∀ w : V,fderiv ℝ (normalizedShear c v) x w=dot (τ x • normal θ x) w) :
    ¬principalSource c x (basisVector 2) := by
  intro prin
  have nu : (basisVector 2 : V)≠0 := by intro e; have bad := congrFun e 2; simp [basisVector] at bad
  have zero := (shear_zero_iff_principal c hx nu push).2 prin
  have e := grad (normal θ x)
  unfold normalizedShear at e
  rw [fderiv_const_mul (shear_diff c v hx),zero] at e
  change _=dotProduct (τ x • normal θ x) (normal θ x) at e
  rw [smul_dotProduct,show dotProduct (normal θ x) (normal θ x)=1 from (angle_frame_gram θ x).1] at e
  exact nz (by simpa using e.symm)

/-- Affine agreement of the placement freezes the signed tilt wherever it
is nonzero and continuous. The conclusion gives a full neighborhood. -/
theorem affine_freezes_tilt (c : Chart) (v : V) (θ τ : V → ℝ) {x : V} (hx : x∈c.source)
    (aff : affinePositive (c.rebase x hx)) (ct : ContinuousAt τ x) (nz : τ x≠0)
    (grad : ∀ᶠ y in 𝓝 x,∀ w : V,fderiv ℝ (normalizedShear c v) y w=dot (τ y • normal θ y) w) :
    τ =ᶠ[𝓝 x] fun _ => τ x := by
  obtain ⟨A,b,_,N,op,base,_,placement⟩ := aff
  let F := fun y => A.mulVec y+b
  let G := fun y => (dot v v)⁻¹*translationShear F (basisVector 2) v y
  have changeG : normalizedShear c v =ᶠ[𝓝 x] G := Filter.mem_of_superset (op.mem_nhds base)
    (fun y hy => by change (dot v v)⁻¹ * (axisForm v (placed c y)-_) = _; rw [show placed c y=F y from placement y hy]; rfl)
  let P := SourcePose.linear A
  let J := (dot v v)⁻¹ • ((axisForm v).comp P-(dot v v/dot (basisVector 2 : V) (basisVector 2)) • axisForm (basisVector 2))
  have dG (y : V) : HasFDerivAt G J y := by
    have hf : HasFDerivAt F P y := P.hasFDerivAt.add_const b
    exact (((axisForm v).hasFDerivAt.comp y hf).sub ((axisForm (basisVector 2)).hasFDerivAt.const_mul _)).const_mul _
  let velocity := fun y => τ y • normal θ y
  have same : ∀ᶠ y in 𝓝 x,∀ i : Fin 3,velocity y i=J (basisVector i) := by
    filter_upwards [eventually_eventually_nhds.mpr changeG,grad] with y eg gy
    intro i; have test := gy (basisVector i)
    change normalizedShear c v =ᶠ[𝓝 y] G at eg
    rw [eg.fderiv_eq,(dG y).fderiv] at test
    simpa only [← show velocity y=τ y • normal θ y from rfl,dot,basisVector,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using test.symm
  have norm (y : V) : dot (velocity y) (velocity y)=τ y^2 := by
    change dotProduct (τ y • normal θ y) (τ y • normal θ y)=_
    rw [smul_dotProduct,dotProduct_smul,show dotProduct (normal θ y) (normal θ y)=1 from (angle_frame_gram θ y).1]
    simp [pow_two]
  have nonzero : ∀ᶠ y in 𝓝 x,τ y+τ x≠0 := (ct.add continuousAt_const).tendsto.eventually
    (isOpen_ne.mem_nhds (show τ x+τ x≠0 by intro h; apply nz; linarith))
  filter_upwards [same,nonzero] with y eq ne
  have vector : velocity y=velocity x := funext fun i => (eq i).trans (same.self_of_nhds i).symm
  have sq : τ y^2=τ x^2 := by rw [← norm,← norm,vector]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (τ y-τ x)*(τ y+τ x)=0 by nlinarith only [sq])).resolve_right ne)

/-- No physical measured regular varying-tilt germ exists under precisely
the inputs of the preceding release's field construction. -/
theorem measured_varying_tilt_exclusion (c : Chart) (inc : incompressible c) (v : V) (L B : ℝ)
    (θ τ : V → ℝ) (hv : dot v v≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B])
    (smooth : ∀ᶠ x in 𝓝 c.base.coords,ContDiffAt ℝ 2 θ x ∧ ContDiffAt ℝ 2 τ x)
    (gradient : ∀ᶠ x in 𝓝 c.base.coords,∀ w : V,fderiv ℝ (normalizedShear c v) x w=dot (τ x • normal θ x) w)
    (nz : τ c.base.coords≠0)
    (speed : (along (normal θ) τ c.base.coords)^2+(along (tangent θ) τ c.base.coords)^2≠0)
    (mixed : measuredBlock (pullMetric (placed c)) θ c.base.coords 0 1≠0)
    (turn : let k := dot v v; let b : SpectralEnd := ⟨k,B-k⁻¹-k*(L-k),L-k⟩; deriv b.mixedSquare (τ c.base.coords)≠0) : False := by
  have fields := measured_varying_tilt c inc v L B θ τ hv push fixed smooth gradient nz speed mixed turn
  let o := c.base.coords
  have st := smooth.self_of_nhds
  have d := angle_frame_diff θ (st.1.differentiableAt (by norm_num))
  have dj := (st.2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have a : ContinuousAt (along (normal θ) τ) o := (dj.clm_apply d.1).continuousAt
  have b : ContinuousAt (along (tangent θ) τ) o := (dj.clm_apply d.2).continuousAt
  have reg := ((a.pow 2).add (b.pow 2)).tendsto.eventually (isOpen_ne.mem_nhds speed)
  have nonzero := st.2.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds nz)
  have src : ∀ᶠ x in 𝓝 o,x∈c.source := c.openSource.mem_nhds c.hasBase
  have inputs := (rebase_incompressible c inc fixed).and ((eventually_eventually_nhds.mpr push).and
    ((eventually_eventually_nhds.mpr (fixedReadings_of_tracePair c L B fixed)).and
    ((eventually_eventually_nhds.mpr gradient).and (src.and (smooth.and (nonzero.and reg))))))
  obtain ⟨x,⟨K,field⟩,ri,ax,read,grad,hx,sm,nt,sp⟩ := (fields.and_eventually inputs).exists
  let k := c.rebase x hx
  have nv : v≠0 := by intro eq; apply hv; simp [eq,dot]
  have alt := commuting_pair_of_readings k L (L^2-2*B) (ri hx) read v nv ax K field.self_of_nhds.2.2.2.1
    (field.mono fun y h => ⟨h.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩)
  rcases alt with aff | pr
  · have constant := affine_freezes_tilt c v θ τ hx aff sm.2.continuousAt nt grad
    exact sp (by simp [along,constant.fderiv_eq])
  · exact nonprincipal_of_measured_tilt c v θ τ hx ax.self_of_nhds nt grad.self_of_nhds pr

end
end Ericksen.OrbitPair
