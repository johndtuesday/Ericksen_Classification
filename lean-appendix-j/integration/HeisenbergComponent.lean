import ClassificationTarget
import AppendixJ.HeisenbergSigns

set_option maxRecDepth 12000

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

/-- The eleven complementary lower debts followed by the 45 complementary
third debts, before differentiating with respect to all seventeen coordinates. -/
noncomputable def heisenbergCoframeRows (d : V) (i : Fin 56) : StateRing :=
  Fin.addCases (fun j => MvPolynomial.map Complex.ofRealHom (lowerDebt d (geometricRhs d) (lowerComplement j)))
    (fun j => MvPolynomial.map Complex.ofRealHom (thirdDebt d (geometricRhs d) (thirdComplement j))) i

/-- A seed of the formal compatibility ideal is already a relation on every
minimal component: use the empty word of spatial differentiations. -/
theorem seed_mem_component {d : V} {I : Ideal StateRing} (component : I ∈ (paperIdeal d).minimalPrimes)
    {p : Poly 17} (seed : p ∈ paperSeeds d) : MvPolynomial.map Complex.ofRealHom p ∈ I := by
  apply component.1.2
  rw [paper_ideal_radical]
  apply Ideal.le_radical
  exact Ideal.subset_span ⟨p,seed,[],rfl⟩

/-- Each of the 45 third rows comes from the original Appendix G ideal. -/
theorem heisenberg_third_mem {d : V} {I : Ideal StateRing} (component : I ∈ (paperIdeal d).minimalPrimes)
    (j : Fin 45) : heisenbergCoframeRows d (Fin.natAdd 11 j) ∈ I := by
  rw [heisenbergCoframeRows,Fin.addCases_right]
  exact seed_mem_component component (Or.inl (Or.inr ⟨j,rfl⟩))

/-- The three retained lower debts occur at positions 0, 3, and 6 within
the eleven listed lower rows. -/
theorem heisenberg_retained_mem {d : V} {I : Ideal StateRing} (component : I ∈ (paperIdeal d).minimalPrimes)
    (j : Fin 3) : heisenbergCoframeRows d (Fin.castAdd 45 ((![0,3,6] : Fin 3 → Fin 11) j)) ∈ I := by
  rw [heisenbergCoframeRows,Fin.addCases_left]
  have equ : ∀ i : Fin 3, lowerComplement ((![0,3,6] : Fin 3 → Fin 11) i) = retainedLower i := by decide
  rw [equ]
  exact seed_mem_component component (Or.inl (Or.inl ⟨j,rfl⟩))

/-- All ordinary minor rows except row 10 are third debts. The frame
reconstruction identity writes row 10 as a scalar multiple of retained
row 6. This is the only additional lower-row identity needed here. -/
theorem ordinary_minor_rows_mem {d : V} {I : Ideal StateRing} (component : I ∈ (paperIdeal d).minimalPrimes)
    (redundant : ∃ c : ℂ, heisenbergCoframeRows d 10 = C c * heisenbergCoframeRows d 6)
    (i : Fin 14) : heisenbergCoframeRows d (heisenbergOrdinaryRows i) ∈ I := by
  have entries : ∀ j : Fin 14, heisenbergOrdinaryRows j = 10 ∨
      ∃ k : Fin 45, heisenbergOrdinaryRows j = Fin.natAdd 11 k := by decide
  obtain eq | ⟨k,eq⟩ := entries i
  · obtain ⟨c,hc⟩ := redundant
    rw [eq,hc]
    exact I.mul_mem_left _ (heisenberg_retained_mem component 2)
  · rw [eq]
    exact heisenberg_third_mem component k

/-- Every row of the progression minor belongs directly to the seed ideal. -/
theorem progression_minor_rows_mem {d : V} {I : Ideal StateRing} (component : I ∈ (paperIdeal d).minimalPrimes)
    (i : Fin 14) : heisenbergCoframeRows d (heisenbergProgressionRows i) ∈ I := by
  have entries : ∀ j : Fin 14,
      (∃ k : Fin 3, heisenbergProgressionRows j = Fin.castAdd 45 ((![0,3,6] : Fin 3 → Fin 11) k)) ∨
      ∃ k : Fin 45, heisenbergProgressionRows j = Fin.natAdd 11 k := by decide
  obtain ⟨k,eq⟩ | ⟨k,eq⟩ := entries i
  · rw [eq]
    exact heisenberg_retained_mem component k
  · rw [eq]
    exact heisenberg_third_mem component k

/-- Multiplier of the surplus lower row in the frame reconstruction audit
(zero-based complementary indices 10 and 6). -/
noncomputable def heisenbergLowerFactor (d : V) : ℂ := (-(d 1-d 2)/(d 0-d 1) : ℝ)

/-- Arithmetic interface shared by the normalized and projective statements.
The ordinary row multiplier is supplied by the frame reconstruction replay. -/
structure HeisenbergMinorInput (d : V) (v w : ℂ) (s u : ℝ) : Prop where
  ordinary : s*u ≠ 1 →
      heisenbergCoframeRows d 10 = C (heisenbergLowerFactor d) * heisenbergCoframeRows d 6 ∧
      heisenbergMinor (heisenbergCoframeRows d) (heisenbergState v w)
        heisenbergOrdinaryRows heisenbergOrdinaryColumns ≠ 0
  progression : s*u = 1 → heisenbergMinor (heisenbergCoframeRows d) (heisenbergState v w)
        heisenbergProgressionRows heisenbergProgressionColumns ≠ 0

/-- The coefficient and factorization inputs from the registered
calculations discharge both minor nonvanishing obligations on the actual rows. -/
theorem heisenberg_input_from_tables (d : V) (v w : ℂ) {s u : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hu : 1 < u)
    (c : Fin 132 → ℤ) (exps : Fin 132 → ℕ × ℕ) (q : Fin 15 → ℤ)
    (pc : ∀ i, 0 < c i) (pq : ∀ i, 0 < q i)
    (extra : heisenbergCoframeRows d 10 = C (heisenbergLowerFactor d) * heisenbergCoframeRows d 6)
    (first : ∃ unit : ℂˣ,
      heisenbergMinor (heisenbergCoframeRows d) (heisenbergState v w) heisenbergOrdinaryRows
        heisenbergOrdinaryColumns = unit * ((((s-1)/(u-1))*u+1 : ℝ) : ℂ) *
          (chamberValue c exps (1/s-1) (u-1) : ℝ))
    (second : s*u = 1 → ∃ unit : ℂˣ,
      heisenbergMinor (heisenbergCoframeRows d) (heisenbergState v w) heisenbergProgressionRows
        heisenbergProgressionColumns = unit * (chamberValue q (fun i => (0,(i : ℕ))) 1 (u-1) : ℝ)) :
    HeisenbergMinorInput d v w s u := by
  obtain ⟨off,on⟩ := heisenberg_minor_cover hs hs1 hu _ _ c exps q pc pq first second
  exact ⟨fun h => ⟨extra,off h⟩,on⟩

/-- J.1.9 on the original cone: one certified Heisenberg minor at a point
bounds the Krull dimension of the entire component, including singular
points. The determinant inputs concern the displayed paper polynomials. -/
theorem heisenberg_component_dimension {d : V} {I : Ideal StateRing}
    (component : I ∈ (paperIdeal d).minimalPrimes) (v w : ℂ)
    (onComponent : heisenbergState v w ∈ zeroLocus I) (s u : ℝ)
    (input : HeisenbergMinorInput d v w s u) :
    ringKrullDim (StateRing ⧸ I) ≤ 3 := by
  haveI : I.IsPrime := component.1.1
  have atPoint : I ≤ RingHom.ker (eval (heisenbergState v w)) := fun _ hp => onComponent _ hp
  have tdeg : Algebra.trdeg ℂ (StateRing ⧸ I) ≤ 3 := by
    by_cases h : s*u = 1
    · exact selected_minor_trdeg I _ atPoint (heisenbergCoframeRows d) _ _
        (progression_minor_rows_mem component) (input.progression h)
    · obtain ⟨rel,det⟩ := input.ordinary h
      exact selected_minor_trdeg I _ atPoint (heisenbergCoframeRows d) _ _
        (ordinary_minor_rows_mem component ⟨_,rel⟩) det
  apply dimension_of_component_trdeg (K := ℂ) I 3
  intro Q hQ
  rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at hQ
  subst Q
  exact tdeg

/-- Excluding the normalized representative excludes every point of its
nonzero weighted scale orbit on the same component. -/
theorem heisenberg_ray_excluded {d : V} {I : Ideal StateRing}
    (component : I ∈ (paperIdeal d).minimalPrimes) (v w : ℂ)
    (large : 3 < ringKrullDim (StateRing ⧸ I))
    {s u : ℝ} (input : HeisenbergMinorInput d v w s u)
    (t : ℂˣ) : scale Frame.weight t (heisenbergState v w) ∉ zeroLocus I := by
  intro hit
  have point := component_scale_closed component t⁻¹ _ hit
  rw [scale_mul,inv_mul_cancel,scale_one] at point
  exact (not_le_of_gt large) (heisenberg_component_dimension component v w point s u input)

end Ericksen.AppendixJ.Integration
