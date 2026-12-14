import CylinderMembership
import ClosedPointContact
import AppendixJ.CylinderRestriction

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial
attribute [local instance] RingHom.ker_isPrime

/-- The original ideal vanishes identically on the plane of cylinder
parameters for each axial director. -/
theorem paperIdeal_le_cylinder_kernel (d : V) (spec : Spectrum d) (m : Fin 3) :
    paperIdeal d ≤ RingHom.ker (cylinderRestriction m) := by
  intro p hp
  exact (cylinder_kernel_iff m p).2 fun a b => complex_cylinder_in_cone d spec m a b p hp

/-- The reduced cylinder surface itself has affine dimension exactly two. -/
theorem cylinder_surface_dimension (m : Fin 3) :
    ringKrullDim (StateRing ⧸ RingHom.ker (cylinderRestriction m)) = 2 := by
  let K := RingHom.ker (cylinderRestriction m)
  let e := cylinderCoordinateEquiv m
  apply le_antisymm
  · apply dimension_of_component_trdeg (K := ℂ) K 2
    intro P hp
    rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at hp
    subst P
    have bound := trdeg_le_of_surjective e.symm.toAlgHom e.symm.surjective
    rw [MvPolynomial.trdeg_of_isDomain] at bound
    simpa using bound
  · rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    simpa [ringKrullDim_eq_zero_of_field] using
      ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := ℂ) (Fin 2)

/-- Each closed cylinder point has ambient local dimension at least two,
even at an unmixed endpoint or at the common cone vertex. -/
theorem cylinder_point_dimension_lower (d : V) (spec : Spectrum d) (m : Fin 3) (a b : ℂ) :
    2 ≤ pointDimension (paperIdeal d) (cylinderState m a b) (complex_cylinder_in_cone d spec m a b) := by
  have hit : cylinderState m a b ∈ zeroLocus (RingHom.ker (cylinderRestriction m)) :=
    fun p hp => (cylinder_kernel_iff m p).1 hp a b
  have lower := point_dimension_mono (paperIdeal_le_cylinder_kernel d spec m) hit
  rwa [point_dimension_eq_global hit,cylinder_surface_dimension] at lower

/-- For each axis at least one irreducible component contains its entire
cylinder surface. Which oversized components meet a cylinder is a separate
incidence question. -/
theorem component_containing_cylinder (d : V) (spec : Spectrum d) (m : Fin 3) :
    ∃ I ∈ (paperIdeal d).minimalPrimes, ∀ a b : ℂ, cylinderState m a b ∈ zeroLocus I := by
  obtain ⟨I,hi,inc⟩ := Ideal.exists_minimalPrimes_le (paperIdeal_le_cylinder_kernel d spec m)
  exact ⟨I,hi,fun a b p hp => (cylinder_kernel_iff m p).1 (inc hp) a b⟩

end Ericksen.AppendixJ.Integration
