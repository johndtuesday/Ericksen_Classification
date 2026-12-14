import Ericksen.PairedShearExclusion
import Ericksen.PhysicalPairedLeafEquations
import Ericksen.PhysicalOneTwistExclusion
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- On a physical simple-spectrum germ with integrable normal label 0,
at least one of the two complementary Cartesian helicities vanishes at
the mark. The two measured shift derivatives enter with the inverse
placement's reciprocal stretch weights. -/
theorem complementary_helicity_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (normal : ∀ᶠ y in 𝓝 f.point,directorHelicity (principalColumn f.axes 0) y=0) :
    directorHelicity (principalColumn f.axes 1) f.point=0 ∨ directorHelicity (principalColumn f.axes 2) f.point=0 := by
  obtain ⟨F,J,u,v,P,Q,pair⟩:=developed_principal_leaf_pair f pos inj normal
  have reg:=pair.2.2.2
  have law:=reg.mono fun y h=>(show sharedPairMetrics F J u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y from
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2⟩)
  have distinct (i j : Fin 3) (ne : i≠j) : (d i)⁻¹≠(d j)⁻¹:=fun eq=>ne (inj (inv_injective eq))
  have cut:=paired_development_shear_exclusion pair.2.1 (inv_pos.mpr (pos 1)) (inv_pos.mpr (pos 2))
    (inv_pos.mpr (pos 0)) (distinct 1 2 (by decide)) (distinct 0 1 (by decide)) (distinct 0 2 (by decide)) law
  obtain ⟨_,_,_,_,_,_,first,second,_⟩:=reg.self_of_nhds
  rw [pair.1] at first second
  rcases cut with h|h
  · exact Or.inl (by rw [first,h,mul_zero])
  · exact Or.inr (by rw [second,h,mul_zero,neg_zero])

/-- If two of three continuous signed readings are active throughout a
neighborhood, the missing label is fixed after restriction. -/
theorem two_leaf_labels_persist {T : Fin 3 → V → ℝ} {z : V} (ct : ∀ i,ContinuousAt (T i) z)
    (two : ∀ᶠ t in 𝓝 z,(twistSupport T t).card=2) :
    ∃ j : Fin 3,∀ᶠ t in 𝓝 z,∀ i,T i t≠0 ↔ i≠j := by
  have one : (twistSupport T z)ᶜ.card=1:=by rw [Finset.card_compl,two.self_of_nhds];decide
  obtain ⟨j,only⟩:=Finset.card_eq_one.mp one
  refine ⟨j,?_⟩
  filter_upwards [two,twist_support_persists ct] with t ht sub
  have eq:=Finset.eq_of_subset_of_card_le sub (by rw [ht,two.self_of_nhds])
  intro i
  have outside : i∈(twistSupport T t)ᶜ ↔ i=j:=by rw [←eq,only];simp
  simpa [twistSupport] using not_congr outside

/-- In the labeling with integrable normal 0, the two surviving signed
twists contradict their measured physical helicities. -/
theorem normal_two_twist_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (active : ∀ᶠ t in 𝓝 f.point,∀ i,principalTwist f.axes i t≠0 ↔ i≠0) : False := by
  have signs : ∀ᶠ y in 𝓝 f.point,∀ i,directorHelicity (principalColumn f.axes i) y≠0 ↔ i≠0 :=(active.and (physical_leaf_twist_zero_iff f)).mono fun y ⟨h,e⟩ i=>(not_congr (e i)).symm.trans (h i)
  have cut:=complementary_helicity_exclusion f pos inj (signs.mono fun _ h=>not_ne_iff.mp (fun n=>((h 0).mp n) rfl))
  exact cut.elim ((signs.self_of_nhds 1).mpr (by decide)) ((signs.self_of_nhds 2).mpr (by decide))

/-- Proposition 13.1 for the original incompressible deformation and
its smooth oriented principal frame. An open patch with exactly two
nonzero signed principal twists is impossible at positive simple fixed
spectrum, for every choice of the absent label. -/
theorem physical_two_twist_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ¬∀ᶠ t in 𝓝 f.point,(twistSupport (principalTwist f.axes) t).card=2 := by
  intro two
  obtain ⟨j,missing⟩:=two_leaf_labels_persist (principalTwist_continuousAt f.frame.self_of_nhds.2.2.2) two
  have ni : Function.Injective Spectrum.nextIndex := by
    intro i k e
    have undo (a : Fin 3) : Spectrum.lastIndex (Spectrum.nextIndex a)=a:=by fin_cases a <;> rfl
    exact (undo i).symm.trans ((congrArg Spectrum.lastIndex e).trans (undo k))
  fin_cases j
  · exact normal_two_twist_exclusion f pos inj missing
  · apply normal_two_twist_exclusion (cycleLeafFrame f) (fun i=>pos _) (inj.comp ni)
    filter_upwards [missing] with t h
    intro i;rw [cycle_leaf_twist,h];fin_cases i <;> decide
  · apply normal_two_twist_exclusion (cycleLeafFrame (cycleLeafFrame f)) (fun i=>pos _) ((inj.comp ni).comp ni)
    filter_upwards [missing] with t h
    intro i;rw [cycle_leaf_twist,cycle_leaf_twist,h];fin_cases i <;> decide

/-- Proposition 13.1 in the Chart language for every smooth oriented
principal frame of the given constant simple spectrum. -/
theorem no_two_twist_universal_patch (c : Chart) (inc : incompressible c) {d : V} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (A : V → Mat)
    (axes : ∀ᶠ y in 𝓝 (placed c c.base.coords),(A y).det=1 ∧ (A y).transpose*A y=1 ∧
      spatialB c y=BlockStress.conjugate (A y) (diagonal d) ∧ ∀ i j,ContDiffAt ℝ ∞ (fun z=>A z i j) y) :
    ¬∀ᶠ y in 𝓝 (placed c c.base.coords),(twistSupport (principalTwist A) y).card=2 :=
  physical_two_twist_exclusion (⟨c,inc,A,axes⟩ : BasedFrame d) pos inj

/-- An oriented frame with the two-twist exclusion exists from pointwise
orthogonal diagonalizability at fixed simple spectrum. -/
theorem simple_patch_two_twist_frame (c : Chart) (inc : incompressible c) {d : V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (diagonal d)) :
    ∃ f : BasedFrame d,f.chart=c ∧ ¬∀ᶠ y in 𝓝 f.point,(twistSupport (principalTwist f.axes) y).card=2 := by
  obtain ⟨f,eq⟩:=basedFrame_of_chart c inc d inj spec
  exact ⟨f,eq,physical_two_twist_exclusion f pos inj⟩

/-- The two-twist open-patch exclusion holds after rebasing at every
sufficiently close physical mark of the same deformation and frame. -/
theorem physical_two_twist_near {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∀ᶠ y in 𝓝 f.point,¬∀ᶠ z in 𝓝 y,(twistSupport (principalTwist f.axes) z).card=2 := by
  let c:=f.chart
  have mem:=c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  have lim : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords) := by
    rw [←base];exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).continuousAt.tendsto
  filter_upwards [lim.eventually (based_meridian_rebase f),c.openTarget.mem_nhds mem] with z available inside
  obtain ⟨_,g,eq,axes⟩:=available
  have pt : g.point=z:=by rw [BasedFrame.point,eq];exact congrArg Current.coords (c.rightInv _ inside)
  simpa only [axes,pt] using physical_two_twist_exclusion g pos inj

/-- The open product-zero implication of §15, p. 45, before using any
dimension bound. The zero label may vary pointwise in the input. -/
theorem physical_product_zero_return {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (zero : ∀ᶠ z in 𝓝 f.point,(∏ i,principalTwist f.axes i z)=0) :
    ∀ᶠ z in 𝓝 f.point,∀ i,principalTwist f.axes i z=0 := by
  have data:=((f.frame.and zero).and ((physical_two_twist_near f pos inj).and (physical_one_twist_near f pos inj)))
  obtain ⟨U,sub,op,mem⟩:=mem_nhds_iff.mp data
  apply mem_of_superset (op.mem_nhds mem)
  apply all_twists_zero_of_chart_exclusions op (fun _ h=>principalTwist_continuousAt (sub h).1.1.2.2.2)
    _ (fun _ h=>(sub h).2.1) (fun _ h=>(sub h).2.2)
  intro z hz
  obtain ⟨i,_,hi⟩:=Finset.prod_eq_zero_iff.mp (sub hz).1.2
  exact ⟨i,hi⟩

/-- Under the fixed-spectrum dimension bound all three signed
principal twists vanish throughout a neighborhood of each physical
mark. The one- and two-twist exclusions are both discharged. -/
theorem physical_all_twists_zero {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) : ∀ᶠ z in 𝓝 f.point,∀ i,principalTwist f.axes i z=0 :=
  physical_twist_return_of_two f pos inj bound (physical_two_twist_near f pos inj)
end
end Ericksen.OneTwist
