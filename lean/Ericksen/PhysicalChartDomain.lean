import Ericksen.PressureContinuation

namespace Ericksen.Phase
open Filter Set Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

def chartHomeomorph (c : Chart) : PartialHomeomorph V V where
  toFun := placed c
  invFun := inverseCoord c
  source := c.source
  target := c.target
  map_source' := fun x hx => c.mapsTo x hx
  map_target' := fun y hy => c.inverseMapsTo y hy
  left_inv' := fun x hx => congrArg Material.coords (c.leftInv x hx)
  right_inv' := fun y hy => congrArg Current.coords (c.rightInv y hy)
  open_source := c.openSource
  open_target := c.openTarget
  continuousOn_toFun := c.smooth.continuousOn
  continuousOn_invFun := c.smoothInverse.continuousOn

theorem chart_image_open (c : Chart) {U : Set V} (op : IsOpen U) (sub : U⊆c.source) :
    IsOpen (placed c '' U) := by
  apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨x,hx,rfl⟩
  have tgt := c.mapsTo _ (sub hx)
  have inv : inverseCoord c (placed c x)=x := congrArg Material.coords (c.leftInv _ (sub hx))
  have near := ((chartHomeomorph c).continuousOn_invFun.continuousAt (c.openTarget.mem_nhds tgt)).tendsto
  have hu : inverseCoord c (placed c x) ∈ U := by rw [inv]; exact hx
  have e : ∀ᶠ y in 𝓝 (placed c x), inverseCoord c y∈U := near.eventually (op.mem_nhds hu)
  filter_upwards [e,c.openTarget.mem_nhds tgt] with y hy ht
  exact ⟨inverseCoord c y,hy,congrArg Current.coords (c.rightInv _ ht)⟩

theorem chart_image_analytic (c : Chart) {U : Set V} (sub : U⊆c.source)
    (a : AnalyticOnNhd ℝ (placed c) U) : AnalyticOnNhd ℝ (inverseCoord c) (placed c '' U) := by
  rintro _ ⟨x,hx,rfl⟩
  let L := fderiv ℝ (placed c) x
  have unit : IsUnit (Cartesian.jac (placed c) x) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (c.oriented _ (sub hx)).ne')
  have eq : (Cartesian.jac (placed c) x).mulVec=L := funext (Cartesian.mat_action _ _)
  have inj : Function.Injective L := eq ▸ Matrix.mulVec_injective_iff_isUnit.mpr unit
  have surj : Function.Surjective L := eq ▸ Matrix.mulVec_surjective_iff_isUnit.mpr unit
  let i := (LinearEquiv.ofBijective L.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  exact (chartHomeomorph c).analyticAt_symm' (i := i) (sub hx) (a x hx) rfl

/-- On a connected smooth solution domain it suffices to have local
pressures and a common Killing germ at each point. The potentials can differ. -/
theorem pressure_on_smooth_domain {U : Set V} (op : IsOpen U) (conn : IsPreconnected U)
    (g h : Generator 0) (f : V → V) (reg : ∀ y∈U, ContDiffAt ℝ 2 f y)
    (push : ∀ y∈U, fderiv ℝ f y (g.field y)=h.field (f y))
    (press : ∀ y∈U, ∃ p, pressureBalances (pullMetric f) p y) {x : V} (hx : x∈U) :
    EqOn (forceSlope f g) (fun _ => forceSlope f g x) U := by
  have flat (y) (hy : y∈U) : HasFDerivAt (𝕜 := ℝ) (forceSlope f g) 0 y := by
    obtain ⟨p,b⟩ := press y hy
    have law : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z ∧ fderiv ℝ f z (g.field z)=h.field (f z) :=
      Filter.mem_of_superset (op.mem_nhds hy) (fun z hz => ⟨(reg z hz).differentiableAt (by norm_num),push z hz⟩)
    exact (hasFDerivAt_const (forceSlope f g y) y).congr_of_eventuallyEq (forceSlope_germ _ _ _ (reg y hy) law b)
  intro y hy
  exact op.is_const_of_fderiv_eq_zero conn (fun y h => (flat y h).differentiableAt.differentiableWithinAt)
    (fun {y} h => (flat y h).fderiv) hy hx

end
end Ericksen.Phase
