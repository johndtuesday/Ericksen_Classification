import AppendixJ.OrbitSpecialization

set_option maxHeartbeats 1300000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P}

/-- One representative per projective reading. Choose the first
nonzero weight-one coordinate, so overlapping charts do not duplicate
points in the curve sums. -/
structure ProjectiveReading (Z : Ideal P) where
  x : Fin 17 → ℂ
  q : Fin 17
  slice : OnSlice Z (eval x) q
  first : ∀ i, cylinderWeight i = 1 → x i ≠ 0 → q ≤ i

theorem ProjectiveReading.normalized (y : ProjectiveReading Z) : y.x y.q = 1 := by
  simpa using y.slice.one

theorem ProjectiveReading.unique_scale (y z : ProjectiveReading Z) (t : ℂˣ)
    (e : z.x = scale cylinderWeight t y.x) : t = 1 ∧ y = z := by
  have same : y.q = z.q := by
    apply le_antisymm
    · apply y.first _ z.slice.weight
      intro zero
      have h := z.normalized
      rw [e,scale,zero,mul_zero] at h
      exact zero_ne_one h
    · apply z.first _ y.slice.weight
      rw [e,scale,y.normalized,mul_one]
      exact pow_ne_zero _ t.ne_zero
  have a := z.normalized
  rw [e,scale,z.slice.weight,pow_one,← same,y.normalized,mul_one] at a
  have one : t = 1 := Units.ext a
  rw [one,scale_one] at e
  exact ⟨one,by cases y; cases z; simp_all⟩

theorem projective_reading_exists
    (stable : ∀ u x, x ∈ zeroLocus Z → scale cylinderWeight u x ∈ zeroLocus Z)
    {x : Fin 17 → ℂ} (hit : x ∈ zeroLocus Z)
    (nz : ∃ i, cylinderWeight i = 1 ∧ x i ≠ 0) :
    ∃ (y : ProjectiveReading Z) (t : ℂˣ), y.x = scale cylinderWeight t x := by
  classical
  let s := Finset.univ.filter fun i => cylinderWeight i = 1 ∧ x i ≠ 0
  have mem (i) : i ∈ s ↔ cylinderWeight i = 1 ∧ x i ≠ 0 := by simp [s]
  have ne : s.Nonempty := nz.imp fun i h => (mem i).2 h
  let q := s.min' ne
  obtain ⟨wt,nq⟩ := (mem q).1 (Finset.min'_mem s ne)
  let t := (Units.mk0 (x q) nq)⁻¹
  have one : eval (scale cylinderWeight t x) (X q) = 1 := by
    rw [eval_X,scale,wt,pow_one]
    exact inv_mul_cancel₀ nq
  refine ⟨⟨scale cylinderWeight t x,q,⟨fun _ h => stable t x hit _ h,wt,one⟩,?_⟩,t,rfl⟩
  intro i wi ni
  exact Finset.min'_le s _ ((mem i).2 ⟨wi,fun e => ni (by simp [scale,e])⟩)

variable (G : GenericSlice K Z)

/-- The global property of the degree-zero function field required by
the scale argument. Its proof is separate from all local unit tests. -/
def GenericSlice.globalUnits : Prop :=
  ∀ a : K, a ≠ 0 → (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
    ∀ y : ProjectiveReading Z, a⁻¹ ∈ G.ring y.q y.x

noncomputable def GenericSlice.cover (units : G.globalUnits) :
    SliceCover K (ProjectiveReading Z) Z where
  φ := G.φ
  p := G.p
  point := G.point
  O y := G.ring y.q y.x
  q y := y.q
  U y := G.regular y.slice
  σ y := (G.φ (X y.q))⁻¹
  nz y := inv_ne_zero (G.survives y.slice)
  scaled _ := rfl
  global := units

end Ericksen.AppendixJ
