import Ericksen.AmbientCompatibilityCone
import Ericksen.ProjectionDimension

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility

/-- At every complex state the jth row of the determining matrix scales
with degree one above the jth state weight, even when the state is incompatible. -/
theorem ambient_row_scaling (d : V) (x : Fin 17 → ℂ) (t : ℂ) (i : Fin 3) (j : Fin 17) :
    eval₂ Complex.ofRealHom (scaleState t x) (circuit d (geometricRhs d) i j)=
    t^(Frame.weight j+1)*eval₂ Complex.ofRealHom x (circuit d (geometricRhs d) i j) := by
  exact weighted_evaluation_law _ Frame.weight (by simpa [stateWeights] using determining_circuit_grade d i j) _ _

/-- The complete complex determining matrix scales by an explicit diagonal
matrix on its output. The input vector is unchanged. -/
theorem ambient_columns_scaling (d : V) (x : Fin 17 → ℂ) (t : ℂ) (v : Fin 3 → ℂ) (j : Fin 17) :
    complexKillingColumns d (scaleState t x) v j=t^(Frame.weight j+1)*complexKillingColumns d x v j := by
  simp only [complexKillingColumns,LinearMap.coe_mk,AddHom.coe_mk,ambient_row_scaling,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro _ _; ring

/-- The rank and entire velocity kernel agree at every nonzero scale of
every abstract state, with no rank, compatibility or regularity premise. -/
theorem ambient_rank_kernel_scaling (d : V) (x : Fin 17 → ℂ) {t : ℂ} (nz : t≠0) :
    let T:=complexKillingColumns d (scaleState t x)
    let B:=complexKillingColumns d x
    LinearMap.ker T=LinearMap.ker B ∧ Module.finrank ℂ (LinearMap.range T)=Module.finrank ℂ (LinearMap.range B) := by
  intro T B
  have ker : LinearMap.ker T=LinearMap.ker B := by
    ext v; change T v=0 ↔ B v=0
    constructor
    · intro h; funext j
      exact (mul_eq_zero.mp ((ambient_columns_scaling d x t v j).symm.trans (congrFun h j))).resolve_left (pow_ne_zero _ nz)
    · intro h; funext j; rw [show T v j=t^(Frame.weight j+1)*B v j from ambient_columns_scaling ..,h]; simp
  have eq := T.finrank_range_add_finrank_ker.trans B.finrank_range_add_finrank_ker.symm
  rw [ker] at eq
  exact ⟨ker,Nat.add_right_cancel eq⟩

/-- At scale zero the determining matrix itself vanishes. -/
theorem origin_determining_zero (d : V) : complexKillingColumns d 0=0 := by
  ext v j
  have z := ambient_columns_scaling d (0 : Fin 17 → ℂ) 0 (Pi.single v 1) j
  have atZero : scaleState (0:ℂ) 0=0 := by funext n; simp [scaleState]
  simpa [atZero] using z

/-- The full complex rank-two pre-level of §H.7.2 is invariant under all
nonzero scales at each prescribed squared length, including isotropic length zero. -/
theorem ambient_prelevel_scaling (d : V) (G : ℂ) (x : AugmentedIndex → ℂ)
    (hx : x∈rankTwoPrelevel d G) (t : ℂ) (nz : t≠0) :
    (fun i => t^(augmentedWeight i)*x i)∈rankTwoPrelevel d G := by
  let S:=x ∘ Sum.inl
  let u:=x ∘ Sum.inr
  let B:=complexKillingColumns d S
  let T:=complexKillingColumns d (scaleState t S)
  have h : S∈zeroLocus (paperIdeal d) ∧ Module.finrank ℂ (LinearMap.range B)=2 ∧ B u=0 ∧ ∑ i,(u i)^2=G := hx
  obtain ⟨ker,rk⟩:=ambient_rank_kernel_scaling d S nz
  have kill : u∈LinearMap.ker T := ker.symm ▸ (show u∈LinearMap.ker B from h.2.2.1)
  have velocity : (fun i : AugmentedIndex => t^(augmentedWeight i)*x i) ∘ Sum.inr=u := by
    funext i; simp [augmentedWeight,u]
  change _∈zeroLocus _ ∧ _ ∧ _ ∧ _
  rw [velocity]
  exact ⟨ambient_compatible_scale d h.1 t,rk.trans h.2.1,kill,h.2.2.2⟩

/-- The universal orbit preserves the ideal of the full augmented pre-level
closure. The resulting ideal identity includes the limit at scale zero. -/
theorem full_prelevel_orbit_stable (d : V) (G : ℂ) :
    orbitStable (vanishingIdeal (rankTwoPrelevel d G)) :=
  orbit_stable_of_point_scaling _ (ambient_prelevel_scaling d G)

/-- On the actual rank-two complex pre-level every nonzero angular level
avoids every minimal component of its closure. -/
theorem full_prelevel_angular_cut {d : V} (G : ℂ) {I : Ideal AugmentedRing}
    (h : I∈(vanishingIdeal (rankTwoPrelevel d G)).minimalPrimes) {A : ℂ} (nz : A≠0) :
    angularPolynomial-C A∉I := angular_level_avoids_component (full_prelevel_orbit_stable d G) h A nz

/-- At nonzero squared speed and nonzero angular level, any subset of
the full rank-two pre-level has both algebraic dimensions at most two.
The only dimension input concerns the original seventeen state coordinates. -/
theorem ambient_angular_dimension_two {d : V} (bound : DimensionBound d)
    {G A : ℂ} (speed : G≠0) (angular : A≠0) (W : Set (AugmentedIndex → ℂ))
    (sub : W⊆rankTwoPrelevel d G) (level : ∀ x∈W,angularExpression x=A) :
    ringKrullDim (AugmentedRing ⧸ vanishingIdeal W)≤2 ∧ Algebra.trdeg ℂ (AugmentedRing ⧸ vanishingIdeal W)≤2 := by
  have cap:=augmented_subset_dimension_two _ W sub (ambient_prelevel_scaling d G) (rank_two_projection_dimension d G speed bound) A angular level
  exact ⟨cap,affine_ring_trdeg_bound _ 2 cap⟩

end
end Ericksen.Plane
