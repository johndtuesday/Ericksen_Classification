import Ericksen.DevelopedPrincipalLeaves
import Ericksen.CyclicPrincipalLabels
import Ericksen.TwistChartReturn
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- One active physical label stays the same near the mark if the support
has cardinality one throughout the neighborhood. -/
theorem one_leaf_label_persists {T : Fin 3 → V → ℝ} {y : V} (ct : ∀ i,ContinuousAt (T i) y)
    (one : ∀ᶠ z in 𝓝 y,(twistSupport T z).card=1) :
    ∃ j : Fin 3,∀ᶠ z in 𝓝 y,∀ i,T i z≠0 ↔ i=j := by
  obtain ⟨j,hj⟩:=Finset.card_eq_one.mp one.self_of_nhds
  refine ⟨j,?_⟩
  filter_upwards [one,twist_support_persists ct] with x hx sub
  have eq:=Finset.eq_of_subset_of_card_le sub (by rw [hx,one.self_of_nhds])
  intro i
  have test : i∈twistSupport T x ↔ i∈({j} : Finset (Fin 3)) := by rw [←eq,hj]
  simpa [twistSupport] using test

/-- A specified sole active signed label contradicts the physical chart
when a different first label is chosen as its integrable normal. -/
theorem physical_labeled_leaf_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {j : Fin 3} (nj : j≠0) (active : ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y≠0 ↔ i=j) : False := by
  have helicity : ∀ᶠ y in 𝓝 f.point,∀ i,directorHelicity (principalColumn f.axes i) y≠0 ↔ i=j := by
    filter_upwards [active,physical_leaf_twist_zero_iff f] with y h iff0
    exact fun i=>(not_congr (iff0 i)).symm.trans (h i)
  apply physical_leaf_transverse_exclusion f pos inj
  · exact helicity.mono fun _ h=>not_ne_iff.mp (fun nz=>nj ((h 0).mp nz).symm)
  filter_upwards [helicity] with y h
  fin_cases j
  · exact (nj rfl).elim
  · exact Or.inl ⟨(h 1).mpr rfl,not_ne_iff.mp fun nz=>(by decide : (2:Fin 3)≠1) ((h 2).mp nz)⟩
  · exact Or.inr ⟨not_ne_iff.mp (fun nz=>(by decide : (1:Fin 3)≠2) ((h 1).mp nz)),(h 2).mpr rfl⟩

/-- Proposition 14.1. In the original spatial coordinates of an actual
incompressible based frame at positive simple fixed spectrum, exactly one
nonzero signed principal twist cannot persist on a neighborhood. No
dimension bound, pressure primitives, or adapted coordinates are assumed. -/
theorem physical_one_twist_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ¬∀ᶠ y in 𝓝 f.point,(twistSupport (principalTwist f.axes) y).card=1 := by
  intro one
  obtain ⟨j,active⟩:=one_leaf_label_persists (principalTwist_continuousAt f.frame.self_of_nhds.2.2.2) one
  by_cases h : j=0
  · subst j
    let g:=cycleLeafFrame f
    have ni : Function.Injective Spectrum.nextIndex := by
      intro i k e
      have undo (a : Fin 3) : Spectrum.lastIndex (Spectrum.nextIndex a)=a := by fin_cases a <;> rfl
      exact (undo i).symm.trans ((congrArg Spectrum.lastIndex e).trans (undo k))
    apply physical_labeled_leaf_exclusion g (fun i=>pos _) (inj.comp ni) (by decide : (2:Fin 3)≠0)
    filter_upwards [active] with y hy
    intro i;rw [cycle_leaf_twist,hy]
    fin_cases i <;> decide
  exact physical_labeled_leaf_exclusion f pos inj h active

/-- The open-patch one-twist exclusion in the original Chart language,
for every smooth oriented principal frame of the constant simple tensor. -/
theorem no_one_twist_universal_patch (c : Chart) (inc : incompressible c) {d : V} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (A : V → Mat)
    (axes : ∀ᶠ y in 𝓝 (placed c c.base.coords),(A y).det=1 ∧ (A y).transpose*A y=1 ∧
      spatialB c y=BlockStress.conjugate (A y) (diagonal d) ∧ ∀ i j,ContDiffAt ℝ ∞ (fun z=>A z i j) y) :
    ¬∀ᶠ y in 𝓝 (placed c c.base.coords),(twistSupport (principalTwist A) y).card=1 :=
  physical_one_twist_exclusion (⟨c,inc,A,axes⟩ : BasedFrame d) pos inj

/-- A smooth oriented principal frame with the open-patch exclusion can
be obtained from pointwise orthogonal diagonalizability alone. -/
theorem simple_patch_one_twist_frame (c : Chart) (inc : incompressible c) {d : V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (diagonal d)) :
    ∃ f : BasedFrame d,f.chart=c ∧ ¬∀ᶠ y in 𝓝 f.point,(twistSupport (principalTwist f.axes) y).card=1 := by
  obtain ⟨f,eq⟩:=basedFrame_of_chart c inc d inj spec
  exact ⟨f,eq,physical_one_twist_exclusion f pos inj⟩

/-- The one-twist exclusion at every nearby physical mark, with the same
signed frame and the same underlying deformation. -/
theorem physical_one_twist_near {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∀ᶠ y in 𝓝 f.point, ¬∀ᶠ z in 𝓝 y,(twistSupport (principalTwist f.axes) z).card=1 := by
  let c:=f.chart
  have mem:=c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  have lim : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords) := by
    rw [←base];exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).continuousAt.tendsto
  filter_upwards [lim.eventually (based_meridian_rebase f),c.openTarget.mem_nhds mem] with z available inside
  obtain ⟨_,g,eq,axes⟩:=available
  have p : g.point=z:=by rw [BasedFrame.point,eq];exact congrArg Current.coords (c.rightInv _ inside)
  simpa only [axes,p] using physical_one_twist_exclusion g pos inj

/-- For the zero-twist return it now suffices to exclude open two-twist
patches in addition to supplying the fixed-spectrum dimension bound. -/
theorem physical_twist_return_of_two {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (two : ∀ᶠ y in 𝓝 f.point, ¬∀ᶠ z in 𝓝 y,(twistSupport (principalTwist f.axes) z).card=2) :
    ∀ᶠ z in 𝓝 f.point,∀ i,principalTwist f.axes i z=0 :=
  physical_zero_twist_return f pos inj bound two (physical_one_twist_near f pos inj)
end
end Ericksen.OneTwist
