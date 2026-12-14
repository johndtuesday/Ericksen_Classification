import Ericksen.ProjectionChartGerm
import Ericksen.CompactSurfaceOrbit

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MvPolynomial

/-- A local C¹ ambient map transports a surface patch when it is an
immersion at the mark and admits a relatively continuous inverse there. -/
theorem transport_surface_patch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) {x : E} (A B : E → E) (patch : SurfacePatch S x)
    (forward : MapsTo A S S) (back : MapsTo B S S) (start : B (A x) = x)
    (undo : ∀ z ∈ S, A (B z) = z) (reg : ContDiffAt ℝ 1 A x)
    (inj : Function.Injective (fderiv ℝ A x)) (cont : ContinuousWithinAt B S (A x)) :
    SurfacePatch S (A x) := by
  obtain ⟨F,D,base,smooth,hd,rank,inside,cover⟩ := patch
  rw [←base] at reg inj
  refine ⟨A ∘ F,(fderiv ℝ A (F 0)).comp D,congrArg A base,reg.comp 0 smooth,
    (reg.differentiableAt (by norm_num)).hasFDerivAt.comp 0 hd,inj.comp rank,
    inside.mono (fun _ h => forward h),?_⟩
  intro W hw
  have pull := cont.tendsto_nhdsWithin back
  rw [start] at pull
  filter_upwards [pull (cover W hw),self_mem_nhdsWithin] with z hz mem
  obtain ⟨t,ht,eq⟩ := hz
  exact ⟨t,ht,(congrArg A eq).trans (undo z mem)⟩

/-- At one point of the real set the dimension bound supplies relative
coverage. Transitivity by smooth ambient immersions with relatively
continuous inverses transports coverage to every other point. -/
theorem projection_atlas_of_transitive_patches (S : Set (AugmentedIndex → ℝ)) (ne : S.Nonempty)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage S)) ≤ 2)
    (immersions : ∀ x ∈ S, ∃ (F : OrbitPlane → AugmentedIndex → ℝ) (D : OrbitPlane →L[ℝ] (AugmentedIndex → ℝ)),
      F 0 = x ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F D 0 ∧ Function.Injective D ∧ ∀ᶠ t in 𝓝 0, F t ∈ S)
    (moves : ∀ x ∈ S, ∀ y ∈ S, ∃ (A B : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ),
      A x = y ∧ MapsTo A S S ∧ MapsTo B S S ∧ B y = x ∧ (∀ z ∈ S, A (B z) = z) ∧
      ContDiffAt ℝ 1 A x ∧ Function.Injective (fderiv ℝ A x) ∧ ContinuousWithinAt B S y) :
    ∀ y : S, ∃ (e : PartialHomeomorph S OrbitPlane) (L : (AugmentedIndex → ℝ) →L[ℝ] OrbitPlane),
      y ∈ e.source ∧ (∀ z : S, e z = L z.val) ∧ ∀ u ∈ e.target, ContDiffAt ℝ 1 (orbitParam e) u := by
  obtain ⟨x,hx,dim⟩ := exists_small_real_tangent S ne bound
  obtain ⟨F,D,base,smooth,hd,inj,inside⟩ := immersions x hx
  have patch : SurfacePatch S x := ⟨F,D,base,smooth,hd,inj,inside,fun W hw => base ▸
    surface_chart_relative_neighborhood S F 0 D (smooth.hasStrictFDerivAt' hd le_rfl) inj inside
      (base ▸ dim) W hw⟩
  intro y
  obtain ⟨A,B,atMark,fwd,rev,start,undo,reg,rank,cont⟩ := moves x hx y.val y.property
  apply projection_chart_from_surface_patch S y
  exact atMark ▸ transport_surface_patch S A B patch fwd rev (atMark ▸ start) undo reg rank (atMark ▸ cont)

/-- Each action map on K agrees there with a C¹ ambient immersion.
No extension is required to be a global ambient diffeomorphism. -/
def OrbitRepresentatives {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
    (K : Set E) [MulAction G K] : Prop :=
  ∀ g : G, ∃ A : E → E, (∀ x : K, A x.val = (g • x).val) ∧
    ∀ x : K, ContDiffAt ℝ 1 A x.val ∧ Function.Injective (fderiv ℝ A x.val)

/-- A rank-two smooth orbit parametrization through each point of the
compact set, and C¹ immersions representing the action, supply a whole
compact orbit with C¹ inverse projection charts at all of its points. -/
theorem compact_orbit_projection_atlas (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty)
    (compact : IsCompact K) (G : Type) [Group G] [MulAction G K] [ContinuousConstSMul G K]
    (rep : OrbitRepresentatives (G := G) K)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K)) ≤ 2)
    (charts : ∀ x : K, ∃ (F : OrbitPlane → AugmentedIndex → ℝ) (D : OrbitPlane →L[ℝ] (AugmentedIndex → ℝ)),
      F 0 = x.val ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F D 0 ∧ Function.Injective D ∧
      ∀ᶠ t in 𝓝 0, ∃ g : G, F t = (g • x).val) :
    ∃ a : K, let S := Subtype.val '' MulAction.orbit G a
      S.Nonempty ∧ IsCompact S ∧ ∀ y : S, ∃ (e : PartialHomeomorph S OrbitPlane) (L : (AugmentedIndex → ℝ) →L[ℝ] OrbitPlane),
        y ∈ e.source ∧ (∀ z : S, e z = L z.val) ∧ ∀ u ∈ e.target, ContDiffAt ℝ 1 (orbitParam e) u := by
  obtain ⟨a,hc⟩ := compact_orbit_of_surface_charts K ne compact G bound (fun x => by
    obtain ⟨F,D,base,smooth,hd,inj,near⟩ := charts x
    exact ⟨F,D,base,smooth.hasStrictFDerivAt' hd le_rfl,inj,near⟩)
  let S := Subtype.val '' MulAction.orbit G a
  have nonempty : S.Nonempty := ⟨a.val,a,MulAction.mem_orbit_self a,rfl⟩
  have incl : vanishingIdeal (complexImage K) ≤ vanishingIdeal (complexImage S) := by
    intro p hp; rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩; exact hp _ ⟨z.val,z.property,rfl⟩
  refine ⟨a,nonempty,hc.image continuous_subtype_val,projection_atlas_of_transitive_patches S nonempty
    ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor incl) (Ideal.Quotient.factor_surjective incl)).trans bound) ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨F,D,base,smooth,hd,inj,near⟩ := charts x
    exact ⟨F,D,base,smooth,hd,inj,near.mono fun t ⟨g,eq⟩ =>
      ⟨g • x,MulAction.mem_orbit_of_mem_orbit g hx,eq.symm⟩⟩
  · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩ _ ⟨_,⟨h,rfl⟩,rfl⟩
    let k := h * g⁻¹
    obtain ⟨A,act,reg⟩ := rep k
    obtain ⟨B,inv,back⟩ := rep k⁻¹
    have preserves (f : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ) (j : G)
        (eq : ∀ z : K, f z.val = (j • z).val) : MapsTo f S S := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨j • z,MulAction.mem_orbit_of_mem_orbit j hz,(eq z).symm⟩
    refine ⟨A,B,?_,preserves A k act,preserves B k⁻¹ inv,?_,?_,(reg _).1,(reg _).2,
      (back _).1.continuousAt.continuousWithinAt⟩
    · simp [act,k,mul_smul]
    · simp [inv,k,mul_smul]
    · rintro _ ⟨z,_,rfl⟩; simp [inv,act]

end
end Ericksen.Plane
