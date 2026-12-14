import Ericksen.BorderedMetric
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Matrix Local Phase Cartesian
open scoped ContDiff

def principalSource (c : Chart) (x u : V) : Prop :=
  ∃ m : ℝ, ∀ w : V, pulledMetric c ⟨x⟩ u w=m*dot u w

theorem shear_zero_iff_principal (c : Chart) {x u v : V} (hx : x∈c.source)
    (nu : u≠0) (push : fderiv ℝ (placed c) x u=v) :
    fderiv ℝ (translationShear (placed c) u v) x=0 ↔ principalSource c x u := by
  have df := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have res (w : V) : pulledMetric c ⟨x⟩ u w=dot (fderiv ℝ (placed c) x u) (fderiv ℝ (placed c) x w) := by
    change dot ((jac (placed c) x).mulVec u) ((jac (placed c) x).mulVec w)=_
    rw [mat_action,mat_action]
  simpa only [principalSource,res] using (shear_principal_iff (placed c) df nu push).2

theorem affine_of_constant_nonprincipal_tilt (c : Chart) (inc : incompressible c)
    (u v : V) (nu : u≠0) (K : ℝ)
    (push : ∀ᶠ x in 𝓝 c.base.coords, fderiv ℝ (placed c) x u=v)
    (pair : ∀ᶠ z in 𝓝 (placed c c.base.coords), tracePair (spatialB c z)=tracePair (spatialB c (placed c c.base.coords)))
    (tilt : let ψ := translationShear (placed c) u v
            ∀ᶠ x in 𝓝 c.base.coords, (∑ i, partialD i ψ x * partialD i ψ x)=K)
    (nonprincipal : ¬ principalSource c c.base.coords u) : affinePositive c := by
  let f := placed c
  let o := c.base.coords
  let ψ := translationShear f u v
  let C := pullMetric f
  let k := dot v v/dot u u
  have reg (x : V) (hx : x∈c.source) : ContDiffAt ℝ ∞ f x := c.smooth.contDiffAt (c.openSource.mem_nhds hx)
  have sm (x : V) (hx : x∈c.source) : ContDiffAt ℝ 2 f x := (reg _ hx).of_le (by decide)
  have law : ∀ᶠ x in 𝓝 o, DifferentiableAt ℝ f x ∧ fderiv ℝ f x u=v := by
    filter_upwards [c.openSource.mem_nhds c.hasBase,push] with x hx eq
    exact ⟨(reg x hx).differentiableAt (by simp),eq⟩
  obtain ⟨p,_,bp,_⟩ := metric_pressures_of_incompressible c inc
  have slope := forceSlope_germ (constantTranslation u) (constantTranslation v) f (sm o c.hasBase)
    (by simpa only [constantTranslation_field] using law) bp
  have poisson : ∀ᶠ x in 𝓝 o, shearLaplacian ψ x=forceSlope f (constantTranslation u) o := by
    filter_upwards [c.openSource.mem_nhds c.hasBase,eventually_eventually_nhds.mpr law,slope] with x hx hl hs
    exact (shear_laplacian_force f u v (sm x hx) hl).trans hs
  have smooth : ∀ᶠ x in 𝓝 o, ContDiffAt ℝ ∞ ψ x := by
    filter_upwards [c.openSource.mem_nhds c.hasBase] with z hz
    exact ((axisForm v).contDiff.contDiffAt.comp z (reg z hz)).sub (contDiffAt_const.mul (axisForm u).contDiff.contDiffAt)
  obtain ⟨L,b,aff⟩ := affine_of_constant_poisson_gradient ψ o _ K smooth poisson tilt
  have der : ∀ᶠ x in 𝓝 o, fderiv ℝ ψ x=L := by
    filter_upwards [eventually_eventually_nhds.mpr aff] with x e
    change ψ =ᶠ[𝓝 x] (fun z => L z+b) at e
    exact e.fderiv_eq.trans (L.hasFDerivAt.add_const b).fderiv
  let h : V := fun i => L (basisVector i)
  have dotL (w : V) : dot h w=L w := by
    conv_rhs => rw [← basis_sum w]
    simp [dot,h,map_sum,map_smul,mul_comm]
  have orth : dot h u=0 := by rw [dotL,← der.self_of_nhds]; exact (shear_principal_iff f law.self_of_nhds.1 nu law.self_of_nhds.2).1
  have nh : h≠0 := by
    intro z; apply nonprincipal
    apply (shear_zero_iff_principal c c.hasBase nu push.self_of_nhds).mp
    rw [der.self_of_nhds]; ext w
    simp [← dotL w,z,dot]
  have continuous : ContinuousAt C o := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (pullMetric_diff f (sm o c.hasBase) i j).continuousAt
  have pp := (law.self_of_nhds.1.continuousAt.tendsto.eventually pair)
  obtain ⟨N,op,mem,_,vol⟩ := inc.1
  have data : ∀ᶠ x in 𝓝 o, (C x).transpose=C x ∧ (C x).mulVec u=h+k • u ∧
      tracePair (C x)=tracePair (C o) ∧ (C x).det=(C o).det := by
    have eqpair (x : V) (hx : x∈c.source) : tracePair (C x)=tracePair (spatialB c (f x)) := by
      have e := congrArg Material.coords (c.leftInv x hx)
      change inverseCoord c (f x)=x at e
      change tracePair ((chartJac f x).transpose*chartJac f x)=tracePair (gradient c.place (inverseCoord c (f x)) * (gradient c.place (inverseCoord c (f x))).transpose)
      rw [chartJac_eq ((reg x hx).differentiableAt (by simp)),e]
      exact gram_pair_swap _
    have det (x : V) (hx : x∈c.source) (hn : x∈N) : (C x).det=1 := by
      change ((chartJac f x).transpose*chartJac f x).det=1
      rw [det_mul,det_transpose,chartJac_eq ((reg x hx).differentiableAt (by simp))]
      change (gradient c.place x).det*(gradient c.place x).det=1
      rw [show (gradient c.place x).det=1 from vol x hn,one_mul]
    filter_upwards [c.openSource.mem_nhds c.hasBase,law,der,pp,op.mem_nhds mem] with x hx df dx px hn
    refine ⟨by simp [C,pullMetric,transpose_mul],?_,(eqpair x hx).trans (px.trans (eqpair o c.hasBase).symm),
      (det x hx hn).trans (det o c.hasBase mem).symm⟩
    funext i
    have g := shear_gradient_flux f df.1 u v df.2 i
    have co : axisForm u (basisVector i)=u i := by simp [axisForm_apply,dot,basisVector]
    change fderiv ℝ ψ x (basisVector i)=(C x).mulVec ((constantTranslation u).field x) i-k*axisForm u (basisVector i) at g
    rw [dx,constantTranslation_field,co] at g
    change (C x).mulVec u i=L (basisVector i)+k*u i
    linarith
  exact affine_of_constant_gram c (fixed_nonprincipal_column nu nh orth continuous data)

theorem TranslationChartAt.variable_tilt_of_nonprincipal {d T U u v y} (a : TranslationChartAt d T U u v y)
    (nu : u≠0) (nonprincipal : ¬ principalSource a.frame.chart a.frame.chart.base.coords u) :
    ∀ K : ℝ, ¬ (∀ᶠ x in 𝓝 a.frame.chart.base.coords, let ψ := translationShear (placed a.frame.chart) u v
                                      (∑ i, partialD i ψ x * partialD i ψ x)=K) := by
  let c := a.frame.chart
  have pair : ∀ᶠ z in 𝓝 (placed c c.base.coords), tracePair (spatialB c z)=tracePair (diagonal d) := by
    filter_upwards [a.frame.frame] with z hz
    rw [hz.2.2.1]; exact BlockStress.pair_conj _ _ hz.2.1
  intro K tilt
  obtain ⟨M,b,_,N,op,mem,_,aff⟩ := affine_of_constant_nonprincipal_tilt c a.frame.inc u v nu K
    (Filter.mem_of_superset (c.openSource.mem_nhds c.hasBase) a.forward_translation)
    (pair.mono fun _ h => h.trans pair.self_of_nhds.symm) tilt nonprincipal
  apply a.nonaffine_forward _ c.hasBase (Cartesian.linear M) b
  filter_upwards [op.mem_nhds mem] with x hx
  simpa [Cartesian.linear_apply] using aff x hx
end
end Ericksen.Frame
