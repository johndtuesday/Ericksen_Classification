import Ericksen.VaryingTiltExclusion

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Polynomial Matrix Local Cartesian Phase Frame Compatibility Tilt
open scoped ContDiff

/-- All nonzero levels where the mixed square or its derivative vanishes
lie in a finite set. The end has nonzero constant terms for every k ≠ 0. -/
theorem mixed_exceptional_finite (b : SpectralEnd) (hk : b.k≠0) :
    ∃ Z : Set ℝ,Z.Finite ∧ ∀ z : ℝ,z≠0 → z∉Z → b.mixedSquare z≠0 ∧ deriv b.mixedSquare z≠0 := by
  have m0 : b.m.eval 0= -b.k*b.k := by simp [SpectralEnd.m,SpectralEnd.a,SpectralEnd.D]
  have h0 : b.h.eval 0= -b.k*b.k := by simp [SpectralEnd.h,m0]
  have ne (p : ℝ[X]) (e : p.eval 0= -b.k*b.k) : p≠0 := by intro zero; simp [zero,hk] at e
  let Z := (fun z : ℝ => z⁻¹) ⁻¹' {t | IsRoot (b.m*b.h) t}
  refine ⟨Z,(finite_setOf_isRoot (mul_ne_zero (ne _ m0) (ne _ h0))).preimage inv_injective.injOn,?_⟩
  intro z nz good
  have G : b.m.eval z⁻¹*b.h.eval z⁻¹≠0 := by simpa [Z,IsRoot] using good
  have shape (w : ℝ) (nw : w≠0) : b.mixedSquare w=w^2*b.m.eval w⁻¹ := by
    simp [SpectralEnd.mixedSquare,SpectralEnd.minorA,SpectralEnd.minorD,SpectralEnd.m,SpectralEnd.a,SpectralEnd.D]
    field_simp [hk,nw]; ring
  have eq : b.mixedSquare =ᶠ[𝓝 z] fun w => w^2*b.m.eval w⁻¹ :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds nz) fun w hw => shape w hw
  have di : HasDerivAt (fun w : ℝ => w⁻¹) (-(z⁻¹)^2) z := by simpa [inv_pow] using hasDerivAt_inv nz
  have dd := ((hasDerivAt_id z).pow 2).mul ((b.m.hasDerivAt _).comp z di)
  have result : deriv b.mixedSquare z=2*z*b.h.eval z⁻¹ := by
    dsimp only [id_eq,Function.comp_apply] at dd
    rw [eq.deriv_eq,dd.deriv]
    simp [SpectralEnd.h]; field_simp [nz]; ring
  rw [shape z nz,result]
  exact ⟨mul_ne_zero (pow_ne_zero _ nz) (left_ne_zero_of_mul G),mul_ne_zero (mul_ne_zero (by norm_num) nz) (right_ne_zero_of_mul G)⟩

private theorem horizontal_speed (θ τ : V → ℝ) {x : V} (dz : along axial τ x=0) (d : fderiv ℝ τ x≠0) :
    (along (normal θ) τ x)^2+(along (tangent θ) τ x)^2≠0 := by
  intro zero
  have n : along (normal θ) τ x=0 := by nlinarith only [zero,sq_nonneg (along (tangent θ) τ x),sq_nonneg (along (normal θ) τ x)]
  have t : along (tangent θ) τ x=0 := by nlinarith only [zero,sq_nonneg (along (tangent θ) τ x),sq_nonneg (along (normal θ) τ x)]
  have entry (i : Fin 3) : fderiv ℝ τ x (axes θ i x)=0 := by
    fin_cases i; exact n; exact t; exact dz
  apply d; ext w
  rw [← ruler_expansion (fun _ => 1) (fun i => axes θ i x) (axes_orthonormal θ x) (by simp) w,map_sum]
  simp [map_smul,entry]

/-- The regular subpatch can always be selected if the measured nonzero shear
tilt varies. Therefore its differential vanishes at the marked point. -/
theorem measured_tilt_derivative_zero (c : Chart) (inc : incompressible c) (v : V) (L B : ℝ)
    (θ τ : V → ℝ) (hv : dot v v≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B])
    (smooth : ∀ᶠ x in 𝓝 c.base.coords,ContDiffAt ℝ 2 θ x ∧ ContDiffAt ℝ 2 τ x)
    (gradient : ∀ᶠ x in 𝓝 c.base.coords,∀ w : V,fderiv ℝ (normalizedShear c v) x w=dot (τ x • normal θ x) w)
    (nz : τ c.base.coords≠0) : fderiv ℝ τ c.base.coords=0 := by
  by_contra var
  let k := dot v v; let o := c.base.coords; let b : SpectralEnd := ⟨k,B-k⁻¹-k*(L-k),L-k⟩
  obtain ⟨Z,fin,good⟩ := mixed_exceptional_finite b hv
  have st := smooth.self_of_nhds
  have levels := frequently_regular_level τ o (st.2.of_le (by decide)) var fin
  have dvar := (st.2.fderiv_right (m := 1) (by norm_num)).continuousAt.eventually_ne var
  have nonzero := st.2.continuousAt.eventually_ne nz
  have src : ∀ᶠ x in 𝓝 o,x∈c.source := c.openSource.mem_nhds c.hasBase
  have gram := measured_gram c inc.1 v L B θ τ hv push fixed gradient
  have inputs := (rebase_incompressible c inc fixed).and ((eventually_eventually_nhds.mpr push).and
    ((eventually_eventually_nhds.mpr fixed).and ((eventually_eventually_nhds.mpr smooth).and
    ((eventually_eventually_nhds.mpr gradient).and (src.and (gram.and (nonzero.and dvar)))))))
  obtain ⟨x,ok,ri,ax,pair,sm,grad,hx,measure,nx,dx⟩ := (levels.and_eventually inputs).exists
  have eq := measured_spectral_entries (pullMetric (placed c)) θ τ k L B hv nx measure.1 measure.2.1 measure.2.2.1 measure.2.2.2
  obtain ⟨D,A,M⟩ := eq
  have square : (measuredBlock (pullMetric (placed c)) θ x 0 1)^2=b.mixedSquare (τ x) := by
    rw [M,A,D]; rfl
  obtain ⟨val,turn⟩ := good (τ x) nx ok
  have mixed : measuredBlock (pullMetric (placed c)) θ x 0 1≠0 := by intro e; apply val; rw [← square,e]; norm_num
  have sc : ContDiffAt ℝ 2 (normalizedShear c v) x := by
    apply contDiffAt_const.mul
    exact ((axisForm v).contDiff.contDiffAt.comp x ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide))).sub
      (contDiffAt_const.mul (axisForm _).contDiff.contDiffAt)
  have dz := (vertical_of_shear θ τ _ (sm.self_of_nhds.1.differentiableAt (by norm_num)) sc nx grad).1
  exact measured_varying_tilt_exclusion (c.rebase x hx) (ri hx) v L B θ τ hv ax pair sm grad nx
    (horizontal_speed θ τ dz dx) mixed turn

/-- A fixed-trace incompressible placement with a measured smooth, nonzero
horizontal shear is affine on an actual neighborhood of the marked point. -/
theorem nonzero_measured_tilt_affine (c : Chart) (inc : incompressible c) (v : V) (L B : ℝ)
    (θ τ : V → ℝ) (hv : dot v v≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B])
    (smooth : ∀ᶠ x in 𝓝 c.base.coords,ContDiffAt ℝ 2 θ x ∧ ContDiffAt ℝ 2 τ x)
    (gradient : ∀ᶠ x in 𝓝 c.base.coords,∀ w : V,fderiv ℝ (normalizedShear c v) x w=dot (τ x • normal θ x) w)
    (nz : τ c.base.coords≠0) : affinePositive c := by
  let o := c.base.coords; let k := dot v v; let f := placed c
  let F := translationShear f (basisVector 2) v
  have src : ∀ᶠ x in 𝓝 o,x∈c.source := c.openSource.mem_nhds c.hasBase
  have zero : ∀ᶠ x in 𝓝 o,fderiv ℝ τ x=0 := by
    filter_upwards [rebase_incompressible c inc fixed,eventually_eventually_nhds.mpr push,eventually_eventually_nhds.mpr fixed,
      eventually_eventually_nhds.mpr smooth,eventually_eventually_nhds.mpr gradient,src,smooth.self_of_nhds.2.continuousAt.eventually_ne nz]
      with x ri ax fp sm grad hx nx
    exact measured_tilt_derivative_zero (c.rebase x hx) (ri hx) v L B θ τ hv ax fp sm grad nx
  obtain ⟨r,pr,h⟩ := Metric.mem_nhds_iff.mp (zero.and smooth)
  have mark : o∈Metric.ball o r := Metric.mem_ball_self pr
  have level : τ =ᶠ[𝓝 o] fun _ => τ o := Filter.mem_of_superset (Metric.ball_mem_nhds o pr) fun x hx =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball o r).isPreconnected
      (fun y hy => ((h hy).2.2.differentiableAt (by norm_num)).differentiableWithinAt) (fun y hy => (h hy).1) hx mark
  have nU : (basisVector 2 : V)≠0 := by intro e; have bad := congrFun e 2; simp [basisVector] at bad
  have nonpr := nonprincipal_of_measured_tilt c v θ τ c.hasBase push.self_of_nhds nz gradient.self_of_nhds
  have fixedS : ∀ᶠ y in 𝓝 (f o),tracePair (spatialB c y)=![L,B] := by
    let g := inverseCoord c
    have iy : g (f o)=o := congrArg Material.coords (c.leftInv _ c.hasBase)
    have tg := c.mapsTo o c.hasBase
    have cg : ContinuousAt g (f o) := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds tg)).continuousAt
    have back : Tendsto g (𝓝 (f o)) (𝓝 o) := by simpa only [iy] using cg.tendsto
    filter_upwards [back.eventually fixed,c.openTarget.mem_nhds tg] with y eq hy
    have df : DifferentiableAt ℝ f (g y) := (c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo _ hy))).differentiableAt (by simp)
    change tracePair ((chartJac f (g y)).transpose*chartJac f (g y))=_ at eq
    rw [chartJac_eq df,gram_pair_swap] at eq; exact eq
  apply affine_of_constant_nonprincipal_tilt c inc (basisVector 2) v nU ((k*τ o)^2) push
    (fixedS.mono fun _ e => e.trans fixedS.self_of_nhds.symm) _ nonpr
  filter_upwards [gradient,src,level] with x gx hx lx
  have df : DifferentiableAt ℝ f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have dF : DifferentiableAt ℝ F x := ((axisForm v).differentiableAt.comp x df).sub ((axisForm _).differentiableAt.const_mul _)
  have coeff (i : Fin 3) : partialD i F x=k*τ o*normal θ x i := by
    have e := gx (basisVector i)
    change fderiv ℝ (fun z => k⁻¹*F z) x (basisVector i)=_ at e
    rw [fderiv_const_mul dF] at e
    change k⁻¹*partialD i F x=dot (τ x • normal θ x) (basisVector i) at e
    simp [dot,basisVector,lx] at e
    field_simp [show k≠0 from hv] at e
    linear_combination e
  change (∑ i,partialD i F x*partialD i F x)=_
  simp only [coeff]; have unit := (angle_frame_gram θ x).1
  change (∑ i,normal θ x i*normal θ x i)=1 at unit
  calc
    _ = (k*τ o)^2 * ∑ i,normal θ x i*normal θ x i := by rw [Finset.mul_sum]; congr 1; ext i; ring
    _ = _ := by rw [unit,mul_one]

end
end Ericksen.OrbitPair
