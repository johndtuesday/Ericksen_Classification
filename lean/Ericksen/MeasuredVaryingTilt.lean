import Ericksen.TiltSpectralGerm
namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

def normalizedShear (c : Chart) (v : V) (x : V) :=
  (dot v v)⁻¹*translationShear (placed c) (basisVector 2) v x

/-- A nonvanishing horizontal gradient has vertically invariant magnitude and angle.
Only symmetry of the Hessian and the two actual moving frame derivatives enter. -/
theorem vertical_of_shear (θ τ ψ : V → ℝ) {x : V} (hd : DifferentiableAt ℝ θ x)
    (sm : ContDiffAt ℝ 2 ψ x) (nz : τ x≠0)
    (grad : ∀ᶠ z in 𝓝 x,∀ v : V,fderiv ℝ ψ z v=dot (τ z • normal θ z) v) :
    along axial τ x=0 ∧ along axial θ x=0 := by
  let n := normal θ; let t := tangent θ
  have proj (X : V → V) : along X ψ =ᶠ[𝓝 x] fun z => τ z*dot (normal θ z) (X z) :=
    grad.mono fun z h => (h (X z)).trans (smul_dotProduct _ _ _)
  have E : along axial ψ =ᶠ[𝓝 x] fun _ => 0 := (proj axial).mono fun z e => by
    rw [e]; simp [dot,axial,normal,basisVector]
  have N : along n ψ =ᶠ[𝓝 x] τ := (proj n).mono fun z e => by simpa only [n,(angle_frame_gram θ z).1,mul_one] using e
  have T : along t ψ =ᶠ[𝓝 x] fun _ => 0 := (proj t).mono fun z e => by simpa only [t,(angle_frame_gram θ z).2.2,mul_zero] using e
  obtain ⟨dn,dt⟩ := angle_frame_diff θ hd
  have bz (X : V → V) : bracket axial X x=dir axial X x := by change dir axial X x-fderiv ℝ (fun _ : V => (basisVector 2 : V)) x (X x)=_; simp
  have h := commutes_on_scalar axial n ψ x sm (differentiableAt_const _) dn
  rw [along_eq N,along_eq E,bz,(angle_frame_derivatives θ hd axial).1,map_smul] at h
  have h' := commutes_on_scalar axial t ψ x sm (differentiableAt_const _) dt
  rw [along_eq T,along_eq E,bz,(angle_frame_derivatives θ hd axial).2,map_smul] at h'
  change along axial τ x-along n (fun _ => (0:ℝ)) x=along axial θ x*along t ψ x at h
  change along axial (fun _ => (0:ℝ)) x-along t (fun _ => (0:ℝ)) x= -along axial θ x*along n ψ x at h'
  rw [T.self_of_nhds] at h; rw [N.self_of_nhds] at h'
  have zero (X : V → V) : along X (fun _ => (0:ℝ)) x=0 := by simp [along]
  simp only [zero,sub_zero,mul_zero] at h h'
  exact ⟨h,neg_eq_zero.mp ((mul_eq_zero.mp h'.symm).resolve_right nz)⟩

/-- The actual normalized shear determines the complete axial Gram column.
Volume and both material traces are recorded on the same neighborhood. -/
theorem measured_gram (c : Chart) (iso : isochoric c) (v : V) (L B : ℝ)
    (θ τ : V → ℝ) (hv : dot v v≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B])
    (gradient : ∀ᶠ x in 𝓝 c.base.coords,∀ w : V,fderiv ℝ (normalizedShear c v) x w=dot (τ x • normal θ x) w) :
    let C := pullMetric (placed c); let k := dot v v
    ∀ᶠ x in 𝓝 c.base.coords,(C x).transpose=C x ∧ (C x).mulVec (axial x)=k • axialFormField θ τ x ∧
      (C x).det=1 ∧ tracePair (C x)=![L,B] := by
  let f := placed c; let C := pullMetric f; let k := dot v v
  let F := translationShear f (basisVector 2) v
  have sh (x : V) (hx : x∈c.source) : ContDiffAt ℝ 2 F x :=
    ((axisForm v).contDiff.contDiffAt.comp x ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide))).sub
      (contDiffAt_const.mul (axisForm _).contDiff.contDiffAt)
  obtain ⟨N,op,mark,_,vol⟩ := iso
  change ∀ᶠ x in 𝓝 c.base.coords,(C x).transpose=C x ∧ (C x).mulVec (axial x)=k • axialFormField θ τ x ∧ (C x).det=1 ∧ tracePair (C x)=![L,B]
  filter_upwards [c.openSource.mem_nhds c.hasBase,op.mem_nhds mark,push,gradient,fixed] with x hx hn px gx fx
  have sm : DifferentiableAt ℝ f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨by simp [C,pullMetric,transpose_mul],?_,?_,fx⟩
  · rw [show (C x).mulVec (axial x)=_ from physical_axial_column c v hx px]
    funext i
    have e := gx (basisVector i)
    change fderiv ℝ (fun z => k⁻¹*F z) x (basisVector i)=_ at e
    rw [fderiv_const_mul ((sh x hx).differentiableAt (by norm_num))] at e
    simp [dot,basisVector,Pi.smul_apply] at e
    change partialD i F x+k*axial x i=k*(axial x i+τ x*normal θ x i)
    change k⁻¹*partialD i F x=τ x*normal θ x i at e
    field_simp [show k≠0 from hv] at e
    linear_combination e
  · change ((chartJac f x).transpose*chartJac f x).det=1
    rw [det_mul,det_transpose,chartJac_eq sm,show (jac f x).det=1 from vol x hn,one_mul]

/-- Starting with the measured gradient of the physical shear, construct the
signed branch, obtain both quotient pressures and produce a second common
infinitesimal isometry on arbitrarily nearby patches. -/
theorem measured_varying_tilt (c : Chart) (inc : incompressible c) (v : V) (L B : ℝ)
    (θ τ : V → ℝ) (hv : dot v v≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B])
    (smooth : ∀ᶠ x in 𝓝 c.base.coords,ContDiffAt ℝ 2 θ x ∧ ContDiffAt ℝ 2 τ x)
    (gradient : ∀ᶠ x in 𝓝 c.base.coords,∀ w : V,fderiv ℝ (normalizedShear c v) x w=dot (τ x • normal θ x) w)
    (nz : τ c.base.coords≠0)
    (speed : (along (normal θ) τ c.base.coords)^2+(along (tangent θ) τ c.base.coords)^2≠0)
    (mixed : measuredBlock (pullMetric (placed c)) θ c.base.coords 0 1≠0)
    (turn : let k := dot v v; let b : SpectralEnd := ⟨k,B-k⁻¹-k*(L-k),L-k⟩; deriv b.mixedSquare (τ c.base.coords)≠0) :
    ∃ᶠ x in 𝓝 c.base.coords,∃ K : V → V,∀ᶠ z in 𝓝 x,DifferentiableAt ℝ K z ∧ along K τ z=0 ∧
      bracket axial K z=0 ∧ (∀ a : ℝ,K z≠a • axial z) ∧ rate (fderiv ℝ K z) 0 ∧
      kills (fun y v w => pulledMetric c ⟨y⟩ v w) K z := by
  let o := c.base.coords; let k := dot v v
  let f := placed c; let C := pullMetric f
  let b : SpectralEnd := ⟨k,B-k⁻¹-k*(L-k),L-k⟩
  let F := translationShear f (basisVector 2) v
  have sh (x : V) (hx : x∈c.source) : ContDiffAt ℝ 2 F x :=
    ((axisForm v).contDiff.contDiffAt.comp x ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide))).sub
      (contDiffAt_const.mul (axisForm _).contDiff.contDiffAt)
  have sc (x : V) (hx : x∈c.source) : ContDiffAt ℝ 2 (normalizedShear c v) x := contDiffAt_const.mul (sh x hx)
  have measure := measured_gram c inc.1 v L B θ τ hv push fixed gradient
  have sm : ContDiffAt ℝ 2 f o := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  have dc : ContinuousAt C o := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (pullMetric_diff f sm i j).continuousAt
  obtain ⟨σ,I,mem,branch,shape⟩ := measured_spectral_germ C θ τ o k L B hv nz dc smooth.self_of_nhds.1.continuousAt
    smooth.self_of_nhds.2.continuousAt measure mixed turn
  let s := b.signedProfiles σ
  have levels := smooth.self_of_nhds.2.continuousAt.tendsto.eventually (branch.openSet.mem_nhds mem)
  have regular : ∀ᶠ x in 𝓝 o,s.Regular (τ x) := levels.mono fun x hx => branch.regular _ hx
  let h : AdaptedTranslation c s := {
    θ := θ, τ := τ, ψ := normalizedShear c v, nonzero := hv, shape := shape, gradient := gradient
    smooth := by
      filter_upwards [smooth,c.openSource.mem_nhds c.hasBase,regular] with x hs hx hr
      exact ⟨hs.1,hs.2,sc x hx,hr⟩
    vertical := by
      filter_upwards [smooth,c.openSource.mem_nhds c.hasBase,regular,eventually_eventually_nhds.mpr gradient] with x hs hx hr g
      exact vertical_of_shear θ τ _ (hs.1.differentiableAt (by norm_num)) (sc x hx) hr.nonzero g }
  exact h.nearby_common_killing inc v push speed branch mem

end
end Ericksen.Tilt
