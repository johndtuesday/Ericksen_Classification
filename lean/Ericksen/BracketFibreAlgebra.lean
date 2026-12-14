import Ericksen.ZeroTwistFibre
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial

/-- Adjoin the nine bracket equations only after forming the actual
prolonged compatibility ideal. -/
def bracketFibreIdeal (d : V) : Ideal StateRing :=
  paperIdeal d ⊔ Ideal.span (Set.range (fun j : Fin 9 => (X (into17 (into15 j)) : StateRing)))

theorem bracket_fibre_membership (d : V) (x : Fin 17 → ℂ) :
    x∈zeroLocus (bracketFibreIdeal d) ↔ x∈zeroLocus (paperIdeal d) ∧ complexBrackets x=0 := by
  constructor
  · intro hx
    refine ⟨zeroLocus_anti_mono (I:=paperIdeal d) (J:=bracketFibreIdeal d) le_sup_left hx,?_⟩
    funext j
    have inc : Ideal.span (Set.range (fun k : Fin 9 => (X (into17 (into15 k)) : StateRing)))≤bracketFibreIdeal d := le_sup_right
    have h:=hx (X (into17 (into15 j))) (inc (Ideal.subset_span ⟨j,rfl⟩))
    simpa [complexBrackets] using h
  · rintro ⟨hx,hb⟩
    have left : paperIdeal d≤vanishingIdeal {x} := fun p hp => (mem_vanishingIdeal_singleton_iff x p).2 (hx p hp)
    have right : Ideal.span (Set.range (fun j : Fin 9 => (X (into17 (into15 j)) : StateRing)))≤vanishingIdeal {x} := by
      apply Ideal.span_le.mpr; rintro _ ⟨j,rfl⟩
      apply (mem_vanishingIdeal_singleton_iff ..).2
      simpa [complexBrackets] using congrFun hb j
    intro p hp; exact (mem_vanishingIdeal_singleton_iff ..).mp ((sup_le left right) hp)

/-- The complex fiber cut has exactly one point. -/
theorem bracket_fibre_locus (d : V) (spec : Spectrum d) :
    zeroLocus (bracketFibreIdeal d)={0} := by
  ext x; rw [bracket_fibre_membership,Set.mem_singleton_iff]
  exact ⟨fun ⟨hx,h⟩ => compatible_zero_brackets spec hx h,by rintro rfl; exact ⟨paper_cone_vertex d,rfl⟩⟩

/-- The radical of the actual cut is the maximal ideal of the origin. -/
theorem bracket_fibre_radical (d : V) (spec : Spectrum d) :
    (bracketFibreIdeal d).radical=vanishingIdeal {(0 : Fin 17 → ℂ)} := by
  rw [←vanishingIdeal_zeroLocus_eq_radical,bracket_fibre_locus d spec]

/-- In the unreduced quotient every polynomial with zero constant value
has a power in the cut ideal. The exponent may depend on the polynomial. -/
theorem bracket_fibre_power (d : V) (spec : Spectrum d) (p : StateRing)
    (h : eval (0 : Fin 17 → ℂ) p=0) : ∃ n : ℕ,p^n∈bracketFibreIdeal d := by
  change p∈(bracketFibreIdeal d).radical
  rw [bracket_fibre_radical d spec,mem_vanishingIdeal_singleton_iff]; exact h

/-- Every element in the unreduced fibre is integral over the coefficient
field. Its difference from its value at the vertex is nilpotent. -/
theorem bracket_fibre_integral (d : V) (spec : Spectrum d) :
    Algebra.IsIntegral ℂ (StateRing ⧸ bracketFibreIdeal d) := by
  constructor; intro z
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
  let c:=eval (0 : Fin 17 → ℂ) p
  obtain ⟨n,hn⟩:=bracket_fibre_power d spec (p-C c) (by simp [c])
  let z:=Ideal.Quotient.mk (bracketFibreIdeal d) p
  have h : (z-algebraMap ℂ _ c)^n=0 := by
    change (Ideal.Quotient.mk _ p-Ideal.Quotient.mk _ (C c))^n=0
    rw [←map_sub,←map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn
  refine ⟨(Polynomial.X-Polynomial.C c)^n,(Polynomial.monic_X_sub_C c).pow n,?_⟩
  simpa using h

/-- The unreduced zero-bracket fibre algebra is finite-dimensional over
the complex numbers. No claim of reducedness or length one is required. -/
theorem bracket_fibre_finite (d : V) (spec : Spectrum d) :
    Module.Finite ℂ (StateRing ⧸ bracketFibreIdeal d) :=
  Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨bracket_fibre_integral d spec,inferInstance⟩

end
end Ericksen.Plane
