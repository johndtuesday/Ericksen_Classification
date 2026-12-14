import Ericksen.PhysicalWeightedOrbit

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian

/-- Complex embedding of one normalized real state and its measured velocity. -/
def augmentedPoint (z : Vec 17 × V) : AugmentedIndex → ℂ :=
  Sum.elim (fun i=>(z.1 i : ℂ)) (fun i=>(z.2 i : ℂ))

/-- Nonzero weighted orbits of a given set of augmented points. -/
def weightedSweep (W : Set (AugmentedIndex → ℂ)) : Set (AugmentedIndex → ℂ) :=
  {y | ∃ x∈W,∃ t : ℂ,t≠0 ∧ y=fun i=>t^(augmentedWeight i)*x i}

theorem weighted_sweep_laws (W : Set (AugmentedIndex → ℂ)) : W⊆weightedSweep W ∧
    ∀ x∈weightedSweep W,∀ t : ℂ,t≠0 → (fun i=>t^(augmentedWeight i)*x i)∈weightedSweep W := by
  constructor
  · intro x hx; exact ⟨x,hx,1,one_ne_zero,by simp⟩
  · rintro _ ⟨x,hx,r,nz,rfl⟩ t nt
    exact ⟨x,hx,t*r,mul_ne_zero nt nz,by funext i; simp [mul_pow,mul_assoc]⟩

/-- For realized states with the specified real velocity line and fixed
bilinear length, the nonzero complex sweeps lie in the actual pre-level
locus. This includes compatibility and preservation of matrix rank. -/
theorem physical_sweep_prelevel (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (K : Set (Vec 17 × V)) (G : ℝ) (data : ∀ z∈K,∃ f : BasedFrame d,
      f.state=z.1 ∧ z.2≠0 ∧ LinearMap.ker (killingColumns d z.1)=Submodule.span ℝ {z.2} ∧ squareSum z.2=G) :
    weightedSweep (augmentedPoint '' K)⊆rankTwoPrelevel d (G : ℂ) := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,t,nt,rfl⟩
  obtain ⟨f,state,nz,line,sq⟩:=data z hz
  rw [←state] at line
  let U:=fun i=>(z.2 i : ℂ)
  let B:=complexKillingColumns d (fun i=>(f.state i : ℂ))
  let T:=complexKillingColumns d (stateOrbitPoint f.state t)
  have orig:=complex_kernel_of_real_line d f.state z.2 nz line
  have orbit:=physical_orbit_kernel f pos inj t nt
  have ker : T U=0 := by
    change U∈LinearMap.ker T
    rw [show LinearMap.ker T=LinearMap.ker B from orbit.1,show LinearMap.ker B=Submodule.span ℂ {U} from orig.1]
    exact Submodule.subset_span (Set.mem_singleton U)
  have mt : ∑ i,(U i)^2=(G : ℂ) := by simpa [U,squareSum] using congrArg Complex.ofReal sq
  let x:=fun i=>t^(augmentedWeight i)*augmentedPoint z i
  have a : x ∘ Sum.inl=stateOrbitPoint f.state t := by funext i; simp [x,augmentedWeight,augmentedPoint,stateOrbitPoint,state]
  have b : x ∘ Sum.inr=U := by funext i; simp [x,augmentedWeight,augmentedPoint,U]
  change x ∘ Sum.inl∈MvPolynomial.zeroLocus (paperIdeal d) ∧
    Module.finrank ℂ (LinearMap.range (complexKillingColumns d (x ∘ Sum.inl)))=2 ∧
    (complexKillingColumns d (x ∘ Sum.inl)) (x ∘ Sum.inr)=0 ∧ ∑ i,((x ∘ Sum.inr) i)^2=_
  rw [a,b]
  exact ⟨physical_orbit_compatible f pos inj t,orbit.2.trans orig.2,ker,mt⟩

/-- A realized collection at fixed nonzero spin has complex Zariski closure
of dimension at most two, under the pre-level dimension bound. Only its
own orbit sweep needs to be invariant. -/
theorem physical_rank_locus_dimension (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (K : Set (Vec 17 × V)) (G : ℝ) (nz : G≠0)
    (data : ∀ z∈K,∃ f : BasedFrame d,f.state=z.1 ∧ z.2≠0 ∧
      LinearMap.ker (killingColumns d z.1)=Submodule.span ℝ {z.2} ∧ squareSum z.2=G)
    (read : ∀ z∈K,angularRateSq z.1 z.2=G)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (rankTwoPrelevel d (G : ℂ)))≤3) :
    ringKrullDim (AugmentedRing ⧸ vanishingIdeal (augmentedPoint '' K))≤2 := by
  let W:=augmentedPoint '' K
  let V₀:=weightedSweep W
  have sweep:=physical_sweep_prelevel d pos inj K G data
  have inc : vanishingIdeal (rankTwoPrelevel d (G : ℂ))≤vanishingIdeal V₀ := fun _ h x hx=>h x (sweep hx)
  apply augmented_subset_dimension_two V₀ W (weighted_sweep_laws W).1 (weighted_sweep_laws W).2
    ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor inc) (Ideal.Quotient.factor_surjective inc)).trans bound) (G : ℂ)
    (by exact_mod_cast nz)
  rintro _ ⟨z,hz,rfl⟩
  exact (angular_polynomial_real z.1 z.2).trans (congrArg Complex.ofReal (read z hz))

end
end Ericksen.Plane
