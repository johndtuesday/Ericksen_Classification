import Ericksen.SharedLeafReadings
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Pullback by a composition agrees with successive measurements of the
two actual placement derivatives. -/
theorem leaf_pull_comp (a : LeafForm) {f g : V → V} {x : V}
    (df : DifferentiableAt ℝ f (g x)) (dg : DifferentiableAt ℝ g x) :
    leafPull (f ∘ g) a x=leafPull g (leafPull f a) x := by
  ext v;unfold leafPull;rw [fderiv_comp x df dg];rfl

/-- The D.1 common leaf coordinates from a cyclic pressure-scaled coframe.
The same oriented placement reads all three forms and both signed shear
coefficients. No preliminary coordinates, flows, or slice primitives are inputs. -/
theorem oriented_leaf_coordinates {a : Fin 3 → LeafForm} {z : V} {k₁ k₂ : V → ℝ}
    (sm : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ ∞ (a i) y)
    (pos : 0<(Matrix.of (fun i j=>a i z (basisVector j)) : Mat).det)
    (cyc : ∀ᶠ y in 𝓝 z,leafCyclic a k₁ k₂ y) :
    ∃ (F : Chart) (P Q : V → ℝ),placed F F.base.coords=z ∧
      ∀ᶠ y in 𝓝 F.base.coords,ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ Q y ∧
        pd 1 P y=0 ∧ pd 2 Q y=0 ∧ pd 2 P y=k₁ (placed F y) ∧ pd 1 Q y= -k₂ (placed F y) ∧
        leafReadings a (placed F) P Q y := by
  have chartReg (c : Chart) {x} (h : x∈c.source) : ContDiffAt ℝ ∞ (placed c) x :=
    c.smooth.contDiffAt (c.openSource.mem_nhds h)
  obtain ⟨c,cz,cm,ct⟩:=preliminary_leaf_chart sm pos (cyc.mono fun _ h A B=>(h A B).1)
  let b:=fun i=>leafPull (placed c) (a i)
  have lc : Tendsto (placed c) (𝓝 c.base.coords) (𝓝 z) := cz ▸ (chartReg c c.hasBase).continuousAt.tendsto
  have regs:=lc.eventually sm
  have sb : ∀ᶠ y in 𝓝 c.base.coords,∀ i,ContDiffAt ℝ ∞ (b i) y := by
    filter_upwards [regs,c.openSource.mem_nhds c.hasBase] with y sy hy
    exact fun i=>leaf_pull_smooth (chartReg c hy) (sy i)
  have cycB : ∀ᶠ y in 𝓝 c.base.coords,leafCyclic b (k₁ ∘ placed c) (k₂ ∘ placed c) y := by
    filter_upwards [regs,c.openSource.mem_nhds c.hasBase,lc.eventually cyc] with y sy hy h
    exact leaf_cyclic_pull ((chartReg c hy).of_le (by decide)) (fun i=>(sy i).differentiableAt (by decide)) h
  obtain ⟨g,P,Q,gc,law⟩:=integrate_leaf_readings sb cycB ct cm
  obtain ⟨F,fg,comp⟩:=compose_leaf_charts c g gc
  have endpt : placed F F.base.coords=z := by rw [comp,fg,Function.comp_apply,gc,cz]
  have lg : Tendsto (placed g) (𝓝 g.base.coords) (𝓝 c.base.coords) := gc ▸ (chartReg g g.hasBase).continuousAt.tendsto
  have lift : ∀ᶠ y in 𝓝 F.base.coords,ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ Q y ∧ leafReadings a (placed F) P Q y := by
    rw [fg]
    filter_upwards [law,lg.eventually (c.openSource.mem_nhds c.hasBase),g.openSource.mem_nhds g.hasBase] with y h hc hg
    refine ⟨h.1,h.2.1,?_⟩
    intro A;unfold leafReadings at h
    simpa only [comp,leaf_pull_comp _ ((chartReg c hc).differentiableAt (by decide)) ((chartReg g hg).differentiableAt (by decide))] using h.2.2 A
  have lf : Tendsto (placed F) (𝓝 F.base.coords) (𝓝 z) := endpt ▸ (chartReg F F.hasBase).continuousAt.tendsto
  refine ⟨F,P,Q,endpt,?_⟩
  filter_upwards [lift,eventually_eventually_nhds.mpr lift,F.openSource.mem_nhds F.hasBase,lf.eventually sm,lf.eventually cyc] with y h loc mem sy eq
  obtain ⟨px,qy,py,qx⟩:=leaf_shift_derivatives ((chartReg F mem).of_le (by decide)) (fun i=>(sy i).differentiableAt (by decide))
    (h.1.differentiableAt (by decide)) (h.2.1.differentiableAt (by decide)) (loc.mono fun _ k=>k.2.2) eq
  exact ⟨h.1,h.2.1,px,qy,py,qx,h.2.2⟩
end
end Ericksen.OneTwist
