import Ericksen.PrincipalCoverDevelopments
import Ericksen.MaterialTranslationDevelopment
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- An everywhere differentiable germ with constant Euclidean symmetric
gradient is represented near its mark by one affine similarity generator. -/
theorem differentiable_constant_rate_generator (H : V → V) (o : V) (a : ℝ)
    (h : ∀ᶠ x in 𝓝 o,DifferentiableAt ℝ H x ∧ rate (fderiv ℝ H x) a) :
    ∃ g : Generator a,H =ᶠ[𝓝 o] g.field := by
  let D:=a • ContinuousLinearMap.id ℝ V
  let K:=fun x=>H x-D x
  have law : ∀ᶠ x in 𝓝 o,DifferentiableAt ℝ K x ∧ rate (fderiv ℝ K x) 0 := by
    filter_upwards [h] with x hx
    have der := hx.1.hasFDerivAt.sub (D.hasFDerivAt (x:=x))
    refine ⟨der.differentiableAt,fun v w=>?_⟩
    have skew:=(generatorOfRate (fderiv ℝ H x) 0 a hx.2).skew v w
    change dot (fderiv ℝ K x v) w+dot v (fderiv ℝ K x w)=_
    rw [show fderiv ℝ K x=fderiv ℝ H x-D from der.fderiv]
    simpa only [mul_zero,zero_mul] using skew
  obtain ⟨k,same,_⟩:=Tilt.generator_of_differentiable_killing K o law
  refine ⟨⟨k.translation,k.rotation,k.skew⟩,?_⟩
  filter_upwards [same] with x hx
  change H x-a • x=(0:ℝ) • x+k.rotation x+k.translation at hx
  change H x=a • x+k.rotation x+k.translation
  rw [zero_smul,zero_add] at hx
  rw [sub_eq_iff_eq_add.mp hx];abel

/-- Pushforward of a local constant-rate Lie equation through a physical
Cartesian placement. The matched generator has the paper's rate −γ. -/
theorem develop_local_metric_rate (c : Chart) (X : V → V) (L : Fin 3 → V → ℝ) (w : V) (γ : ℝ)
    (data : ∀ᶠ x in 𝓝 c.base.coords,DifferentiableAt ℝ X x ∧ netMetricRate L w X γ x ∧
      ∀ u v,Tilt.derivativeMetric (placed c) x u v=netMetric L w x u v) :
    ∃ h : Generator (-γ),∀ᶠ x in 𝓝 c.base.coords,
      fderiv ℝ (placed c) x (X x)=h.field (placed c x) := by
  let f:=placed c
  let l:=inverseCoord c
  let o:=c.base.coords
  let H:=(fun z=>fderiv ℝ f z (X z)) ∘ l
  have sf (x) (hx : x∈c.source) : ContDiffAt ℝ 2 f x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have sl (y) (hy : y∈c.target) : DifferentiableAt ℝ l y :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have left (x) (hx : x∈c.source) : l (f x)=x := congrArg Material.coords (c.leftInv _ hx)
  have right (y) (hy : y∈c.target) : f (l y)=y := congrArg Current.coords (c.rightInv _ hy)
  have law (x) (hx : x∈c.source) : H ∘ f =ᶠ[𝓝 x] fun z=>fderiv ℝ f z (X z) :=
    Filter.mem_of_superset (c.openSource.mem_nhds hx) fun z hz=>by simp [H,Function.comp_def,left z hz]
  have back : Tendsto l (𝓝 (f o)) (𝓝 o) := by
    have h : Tendsto l (𝓝 (f o)) (𝓝 (l (f o))) := (sl _ (c.mapsTo _ c.hasBase)).continuousAt.tendsto
    simpa only [left o c.hasBase] using h
  have regs : ∀ᶠ y in 𝓝 (f o),DifferentiableAt ℝ H y ∧ rate (fderiv ℝ H y) (-γ) := by
    filter_upwards [back.eventually (eventually_eventually_nhds.mpr data),c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)] with y rows mem
    have hx:=c.inverseMapsTo y mem
    have onto : Function.Surjective (fderiv ℝ f (l y)) :=
      LinearMap.surjective_of_injective (f:=(fderiv ℝ f (l y)).toLinearMap) (placed_derivative_injective _ hx)
    have hy:=rows.self_of_nhds
    have dh : DifferentiableAt ℝ H y :=
      (((sf _ hx).fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl |>.clm_apply hy.1).comp y (sl _ mem)
    refine ⟨dh,fun a b=>?_⟩
    obtain ⟨u,rfl⟩:=onto a
    obtain ⟨v,rfl⟩:=onto b
    have eq := Tilt.development_lie_reading f X H (x:=l y) (sf _ hx) hy.1 ((right y mem).symm ▸ dh) (law _ hx) u v
    rw [right y mem] at eq
    rw [eq]
    have gram (u v) : (fun z=>Tilt.derivativeMetric f z u v) =ᶠ[𝓝 (l y)] (fun z=>netMetric L w z u v) :=
      rows.mono fun _ h=>h.2.2 u v
    change fderiv ℝ (fun z=>Tilt.derivativeMetric f z u v) (l y) (X (l y))+_+_ =
      2*(-γ)*Tilt.derivativeMetric f (l y) u v
    have pt (a b) : Tilt.derivativeMetric f (l y) a b=netMetric L w (l y) a b:=hy.2.2 a b
    simp only [(gram u v).fderiv_eq,pt]
    simpa only [mul_neg,neg_mul] using hy.2.1 u v
  obtain ⟨g,h⟩:=differentiable_constant_rate_generator H _ _ regs
  exact ⟨g,(law o c.hasBase).symm.trans ((sf o c.hasBase).continuousAt.tendsto.eventually h)⟩
end
end Ericksen.OneTwist
