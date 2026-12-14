import AppendixJ.OrdinaryLocalRing

namespace Ericksen.AppendixJ
open MvPolynomial

/-- The equation z[left] = sign * z[right] in displacement coordinates.
Slot zero is identically zero, so a zero cut uses right = 0. -/
structure NormalCut where
  left : Fin 17
  right : Fin 17
  sign : ℤ

/-- Each of the seventeen slots is accounted for. The two right sides must
be free or zero, which rules out a circular use of the two equations. -/
structure SlotPartition (s n : ℕ) where
  solved : Fin s → Fin 17
  free : Fin n → Fin 17
  first : NormalCut
  second : NormalCut
  firstSource : first.right = 0 ∨ ∃ j, first.right = free j
  secondSource : second.right = 0 ∨ ∃ j, second.right = free j
  cover : ∀ i, i = 0 ∨ i = 1 ∨ i = first.left ∨ i = second.left ∨
    (∃ j, i = solved j) ∨ ∃ j, i = free j

/-- A section specifies the order of the successive ideal memberships.
The separation proof concerns the linear readings alone. It does not
assert that the required powers belong to any particular quadratic ideal. -/
structure NormalSection (s n : ℕ) where
  slots : SlotPartition s n
  readings : Fin n → MvPolynomial (Fin n) ℂ
  powers : Fin n → ℕ
  separate : ∀ v : Fin n → ℂ, (∀ i, eval v (readings i) = 0) → v = 0

/-- Successive powers of individual coordinates, indexed in witness order. -/
noncomputable def coordinateSection {s n : ℕ} (p : SlotPartition s n)
    (e : Fin n → ℕ) : NormalSection s n :=
  ⟨p, X, e, fun v h => funext fun i => by simpa using h i⟩

/-- J.7.2 with the two angle-dependent linear combinations from the paper. -/
noncomputable def ordinarySection (a : ℂ) : NormalSection 7 6 :=
  ⟨⟨ordinarySolvedSlots, ordinaryFreeSlots, ⟨2,0,0⟩, ⟨4,0,0⟩,
    by decide, by decide, by decide⟩, ordinaryReadings a, fun _ => 2,
    ordinaryReadings_separate a⟩

/-- On G₊ the fourth reading is z₇ + z₁₁. It is not z₇ by itself. -/
noncomputable def plusReadings : Fin 6 → MvPolynomial (Fin 6) ℂ :=
  ![X 0, X 1, X 2, X 3 + X 4, X 4, X 5]

theorem plus_readings_separate (v : Fin 6 → ℂ)
    (hv : ∀ i, eval v (plusReadings i) = 0) : v = 0 := by
  have last : v 4 = 0 := by simpa [plusReadings] using hv 4
  funext i
  have h := hv i
  fin_cases i <;> simp [plusReadings, last] at h ⊢ <;> exact h

/-- G₊ away from the quartic collision. -/
noncomputable def plusSection : NormalSection 7 6 :=
  ⟨⟨![3,5,8,10,12,14,16], ![6,9,13,7,11,2], ⟨4,0,0⟩, ⟨15,0,0⟩,
    by decide, by decide, by decide⟩, plusReadings, fun _ => 2, plus_readings_separate⟩

/-- G₋ with r ≠ 1. The fourth and third powers are powers of z₂ and z₁₄. -/
noncomputable def minusSection : NormalSection 6 7 :=
  coordinateSection ⟨![3,5,10,12,13,16], ![9,4,6,7,2,14,15],
    ⟨8,6,1⟩, ⟨11,4,1⟩, by decide, by decide, by decide⟩ ![2,2,2,2,4,3,2]

/-- G₋ with r = 1. Use z₈ as the free coordinate and eliminate z₂. -/
noncomputable def minusCollisionSection : NormalSection 6 7 :=
  coordinateSection ⟨![3,5,10,12,13,16], ![9,4,8,7,11,14,15],
    ⟨6,8,1⟩, ⟨2,15,-1⟩, by decide, by decide, by decide⟩ ![2,2,2,4,2,2,2]

/-- Table 27, first pair of measurements. The cubic is in z₃. -/
noncomputable def endpointFirst : NormalSection 5 8 :=
  coordinateSection ⟨![5,7,8,10,12], ![3,6,9,11,13,14,15,16],
    ⟨4,16,-1⟩, ⟨2,14,1⟩, by decide, by decide, by decide⟩ ![3,2,2,2,2,2,2,2]

/-- Table 27, second pair. The cubic is now in z₂. -/
noncomputable def endpointSecond : NormalSection 5 8 :=
  coordinateSection ⟨![5,7,8,10,12], ![2,4,9,11,13,14,15,16],
    ⟨6,4,-1⟩, ⟨3,16,1⟩, by decide, by decide, by decide⟩ ![3,2,2,2,2,2,2,2]

/-- Table 27, third pair. It has the first power list but different cuts. -/
noncomputable def endpointThird : NormalSection 5 8 :=
  coordinateSection ⟨![5,7,8,10,12], ![3,6,9,11,13,14,15,16],
    ⟨2,11,-1⟩, ⟨4,16,-1⟩, by decide, by decide, by decide⟩ ![3,2,2,2,2,2,2,2]

/-- The extra h = 2 section of J.7.4 starts with the cube of z₄. -/
noncomputable def endpointGap : NormalSection 5 8 :=
  coordinateSection ⟨![5,7,8,10,12], ![4,6,9,11,13,14,15,16],
    ⟨2,16,1⟩, ⟨3,6,1⟩, by decide, by decide, by decide⟩ ![3,2,2,2,2,2,2,2]

end Ericksen.AppendixJ
