import Ericksen.CompactRadialOrbit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology

/-- A regular two-dimensional parametrization at the mark, whose local
images are neighborhoods in the specified real set. -/
def SurfacePatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) (x : E) : Prop :=
  ∃ (F : OrbitPlane → E) (D : OrbitPlane →L[ℝ] E), F 0 = x ∧ ContDiffAt ℝ 1 F 0 ∧
    HasFDerivAt F D 0 ∧ Function.Injective D ∧ (∀ᶠ u in 𝓝 0, F u ∈ K) ∧
    ∀ W ∈ 𝓝 (0 : OrbitPlane), F '' W ∈ 𝓝[K] x

/-- The two projections and inverse identities hold on open sets after
shrinking the germs. The inverse parametrization is C¹ at every point
of the resulting chart target. -/
theorem projection_chart_of_inverse_germs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (x : K) (L : E →L[ℝ] OrbitPlane) (G : OrbitPlane → E)
    (smooth : ContDiffAt ℝ 1 G (L x.val)) (inside : ∀ᶠ u in 𝓝 (L x.val), G u ∈ K)
    (right : ∀ᶠ u in 𝓝 (L x.val), L (G u) = u) (left : ∀ᶠ y in 𝓝[K] x.val, G (L y) = y) :
    ∃ e : PartialHomeomorph K OrbitPlane, x ∈ e.source ∧ (∀ y : K, e y = L y.val) ∧
      ∀ u ∈ e.target, ContDiffAt ℝ 1 (orbitParam e) u := by
  classical
  let f := fun y : K => L y.val
  let g := fun u => if h : G u ∈ K then (⟨G u,h⟩ : K) else x
  have fc : Continuous f := L.continuous.comp continuous_subtype_val
  have good (u) (hu : G u ∈ K) : (g u).val = G u := by simp [g,hu]
  let A := interior {y : K | g (f y) = y}
  let B := interior {u | G u ∈ K ∧ L (G u) = u ∧ ContDiffAt ℝ 1 G u}
  have ax : x ∈ A := by
    apply mem_interior_iff_mem_nhds.mpr
    have near : ∀ᶠ y : K in 𝓝 x, G (L y.val) = y.val :=
      (show Tendsto Subtype.val (𝓝 x) (𝓝[K] x.val) from tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,Eventually.of_forall Subtype.property⟩).eventually left
    filter_upwards [near] with y hy
    exact Subtype.ext ((good _ (hy ▸ y.property)).trans hy)
  have bx : f x ∈ B := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [inside,right,smooth.eventually (by norm_num)] with u h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  have facts (u) (hu : u ∈ B) : G u ∈ K ∧ L (G u) = u ∧ ContDiffAt ℝ 1 G u := (interior_subset (s := {u | G u ∈ K ∧ L (G u) = u ∧ ContDiffAt ℝ 1 G u}) hu)
  have agrees (u) (hu : u ∈ B) : (fun z => (g z).val) =ᶠ[𝓝 u] G := by
    filter_upwards [isOpen_interior.mem_nhds hu] with z hz
    exact good _ (facts _ hz).1
  have gc (u) (hu : u ∈ B) : ContinuousAt g u := by
    apply Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr
    exact (facts _ hu).2.2.continuousAt.congr (agrees u hu).symm
  let U := A ∩ f ⁻¹' B
  let V := B ∩ g ⁻¹' A
  have un : IsOpen U := isOpen_interior.inter (isOpen_interior.preimage fc)
  have vn : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    exact inter_mem (isOpen_interior.mem_nhds hu.1) ((gc _ hu.1) (isOpen_interior.mem_nhds hu.2))
  have gf (y) (hy : y ∈ A) : g (f y) = y := (interior_subset (s := {y : K | g (f y) = y}) hy)
  have fg (u) (hu : u ∈ B) : f (g u) = u := (congrArg L (good _ (facts u hu).1)).trans (facts u hu).2.1
  let e : PartialHomeomorph K OrbitPlane := {
    toFun := f, invFun := g, source := U, target := V
    map_source' := fun y hy => ⟨hy.2,show g (f y) ∈ A by rw [gf y hy.1]; exact hy.1⟩
    map_target' := fun u hu => ⟨hu.2,show f (g u) ∈ B by rw [fg u hu.1]; exact hu.1⟩
    left_inv' := fun y hy => gf y hy.1
    right_inv' := fun u hu => fg u hu.1
    open_source := un, open_target := vn
    continuousOn_toFun := fc.continuousOn
    continuousOn_invFun := fun u hu => (gc u hu.1).continuousWithinAt }
  exact ⟨e,⟨ax,bx⟩,fun _ => rfl,fun u hu => (facts _ hu.1).2.2.congr_of_eventuallyEq (agrees u hu.1)⟩

/-- An injective rank-two derivative and relative neighborhood coverage
produce an ambient linear projection chart by inverse function theory. -/
theorem projection_chart_from_surface_patch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (x : K) (patch : SurfacePatch K x.val) :
    ∃ (e : PartialHomeomorph K OrbitPlane) (L : E →L[ℝ] OrbitPlane),
      x ∈ e.source ∧ (∀ y : K, e y = L y.val) ∧ ∀ u ∈ e.target, ContDiffAt ℝ 1 (orbitParam e) u := by
  obtain ⟨F,D,base,smooth,hd,inj,inside,cover⟩ := patch
  obtain ⟨left,eq⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let L := left.toContinuousLinearMap
  let q := L ∘ F
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ OrbitPlane).toContinuousLinearMap 0 := by
    have h := L.hasFDerivAt.comp 0 hd
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    exact (LinearMap.congr_fun eq v).symm
  have sq : ContDiffAt ℝ 1 q 0 := L.contDiff.contDiffAt.comp 0 smooth
  let inv := sq.localInverse dq le_rfl
  have iv : inv (q 0) = 0 := sq.localInverse_apply_image dq le_rfl
  have si : ContDiffAt ℝ 1 inv (q 0) := sq.to_localInverse dq le_rfl
  have strict := sq.hasStrictFDerivAt' dq le_rfl
  have lr : ∀ᶠ t in 𝓝 (0 : OrbitPlane), inv (q t) = t := strict.eventually_left_inverse
  have rr : ∀ᶠ u in 𝓝 (q 0), q (inv u) = u := strict.eventually_right_inverse
  have val : q 0 = L x.val := congrArg L base
  have sG : ContDiffAt ℝ 1 (F ∘ inv) (q 0) := (show ContDiffAt ℝ 1 F (inv (q 0)) by rwa [iv]).comp (q 0) si
  have landing := si.continuousAt.tendsto.eventually (iv ▸ inside)
  have back : ∀ᶠ y in 𝓝[K] x.val, F (inv (L y)) = y := by
    filter_upwards [cover {u | inv (q u) = u} lr] with y hy
    obtain ⟨u,hu,rfl⟩ := hy
    exact congrArg F hu
  obtain ⟨e,mark,proj,reg⟩ := projection_chart_of_inverse_germs K x L (F ∘ inv)
    (val ▸ sG) (val ▸ landing) (val ▸ rr) back
  exact ⟨e,L,mark,proj,reg⟩

end
end Ericksen.Plane
