import Ericksen.RealTangentPatch

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial

/-- The original set has a nonempty principal patch on all of which the
real algebraic tangent has dimension at most two. -/
theorem small_real_tangent_patch (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K))≤2) :
    ∃ h : MvPolynomial AugmentedIndex ℝ,(∃ x∈K,eval x h≠0) ∧
      ∀ x∈K,eval x h≠0 → Module.finrank ℝ (realAlgebraicTangent K x)≤2 := by
  obtain ⟨s,size,f,_,integral⟩:=real_normalization_dimension K ne bound
  obtain ⟨φ,relations⟩:=normalization_fiber_equations K f integral
  obtain ⟨h,point,test⟩:=simultaneous_tangent_patch K ne φ relations Finset.univ
  refine ⟨h,point,?_⟩
  intro x hx nh
  let L : realAlgebraicTangent K x →ₗ[ℝ] (Fin s → ℝ) := LinearMap.pi fun i=>
    (fderiv ℝ (fun y=>eval y (φ i)) x).toLinearMap.comp (realAlgebraicTangent K x).subtype
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    change L v=0 at hv
    apply Subtype.ext
    funext j
    apply test x hx nh v v.property _ j (Finset.mem_univ j)
    intro i
    rw [direction_value_fderiv]
    exact congrFun hv i
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans (by simpa using size)

/-- At least one point of the given real set has small tangent under the
dimension bound for the complex closure of its real embedded points. -/
theorem exists_small_real_tangent (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K))≤2) :
    ∃ x∈K,Module.finrank ℝ (realAlgebraicTangent K x)≤2 := by
  obtain ⟨_,⟨x,hx,nh⟩,all⟩:=small_real_tangent_patch K ne bound
  exact ⟨x,hx,all x hx nh⟩

/-- Restriction to a principal open patch leaves the algebraic tangent
at each surviving point unchanged. -/
theorem principal_patch_tangent (K : Set (AugmentedIndex → ℝ)) (g : MvPolynomial AugmentedIndex ℝ)
    (x : AugmentedIndex → ℝ) (hx : x∈K) (ng : eval x g≠0) :
    realAlgebraicTangent {y∈K | eval y g≠0} x=realAlgebraicTangent K x := by
  apply le_antisymm
  · intro v hv
    apply (Submodule.mem_iInf _).mpr; intro p
    exact (Submodule.mem_iInf _).mp hv ⟨p.val,fun y hy=>p.property y hy.1⟩
  · intro v hv
    apply (Submodule.mem_iInf _).mpr; intro p
    change fderiv ℝ (fun y=>eval y p.val) x v=0
    rw [←direction_value_fderiv]
    exact tangent_patch_equation K g p.val x v hx ng (fun y hy nz=>p.property y ⟨hy,nz⟩) hv

/-- The small-tangent points are Zariski dense in the given real set,
including when the closure has components of different dimensions. -/
theorem small_tangent_vanishing_ideal (K : Set (AugmentedIndex → ℝ))
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K))≤2) :
    vanishingIdeal {x∈K | Module.finrank ℝ (realAlgebraicTangent K x)≤2}=vanishingIdeal K := by
  apply le_antisymm _ (fun _ hp x hx=>hp x hx.1)
  intro g zero x hx
  by_contra ng
  let U:={y∈K | eval y g≠0}
  have incl : vanishingIdeal (complexImage K)≤vanishingIdeal (complexImage U) := by
    intro p hp; rintro _ ⟨y,hy,rfl⟩; exact hp _ ⟨y,hy.1,rfl⟩
  have small:=(ringKrullDim_le_of_surjective (Ideal.Quotient.factor incl)
    (Ideal.Quotient.factor_surjective incl)).trans bound
  obtain ⟨y,hy,dim⟩:=exists_small_real_tangent U ⟨x,hx,ng⟩ small
  rw [show realAlgebraicTangent U y=realAlgebraicTangent K y from principal_patch_tangent K g y hy.1 hy.2] at dim
  exact hy.2 (zero y ⟨hy.1,dim⟩)

end
end Ericksen.Plane
