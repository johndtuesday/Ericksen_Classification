import AppendixJ.SectionAmbient

namespace Ericksen.AppendixJ.Section
open MvPolynomial IsLocalRing
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000

/-- X₀ is the displacement along the line. It is independent of all
normal variables. In particular it does not enter their ideal. -/
def normal (i : Fin 17) : Poly 17 := if i = 0 then 0 else X i
def transverse := Ideal.span (Set.range normal)

/-- The coordinate at index nine is based at the current angle.
This translation is applied to the ambient equations after differentiation. -/
def chart (a : ℂ) (i : Fin 17) : Poly 17 :=
  X i + C (cylinderPoint a i) - if i = 9 then X 0 else 0

def movingIdeal {r n m : ℕ} (a : ℂ) (rows : Fin r → Poly 17) (c : NormalSection n m) :=
  Ideal.span (Set.range (bind₁ (chart a) ∘ rows)) ⊔
    Ideal.span {normal 1, measurement c.slots.first normal, measurement c.slots.second normal}

/-- Allow a cleared denominator which is a unit at this point. -/
def germ (K : Ideal (Poly 17)) (p : Poly 17) : Prop :=
  ∃ d : Poly 17, MvPolynomial.constantCoeff d ≠ 0 ∧ d*p ∈ K

/-- The normal degree of the error matters. An error merely of total
degree three would wrongly admit terms with a single normal factor. -/
def RelativeData {n m : ℕ} (K : Ideal (Poly 17)) (c : NormalSection n m) : Prop :=
  (∀ i, germ (K ⊔ (Ideal.span (Set.range (normal ∘ c.slots.free)) ⊔ vars 17 * transverse))
    (normal (c.slots.solved i))) ∧
  ∃ Q : Set (Poly m), PowerWitness Q c.readings c.powers ∧
    ∀ p ∈ Q, p.IsHomogeneous 2 ∧
      germ (K ⊔ (vars 17 * transverse^2)) (bind₁ (normal ∘ c.slots.free) p)

variable {B : Type*} [CommRing B] [Algebra ℂ B]

def coordinates (a : ℂ) (x : Fin 17 → B) (i : Fin 17) :=
  if i = 0 then x 0 - algebraMap ℂ B a else movingNormals x i

theorem chart_eval (x : Fin 17 → B) (a : ℂ) (i : Fin 17) :
    aeval (coordinates a x) (chart a i) = x i := by
  by_cases k : i = 9
  · subst i
    simp [chart,coordinates,movingNormals,cylinderPoint,cylinderPolynomials]
    ring
  by_cases l : i = 0
  · subst i; simp [chart,coordinates,cylinderPoint,cylinderPolynomials]
  by_cases j : i = 1 <;>
    simp [chart,coordinates,movingNormals,cylinderPoint,cylinderPolynomials,k,l,j]

theorem normal_eval (x : Fin 17 → B) (a : ℂ) (i : Fin 17) :
    aeval (coordinates a x) (normal i) = movingNormals x i := by
  by_cases k : i = 0
  · subst i; simp [normal,movingNormals,cylinderPolynomials]
  simp [normal,k,coordinates]

variable [IsLocalRing B]
theorem coordinates_centered {a : ℂ} (x : Fin 17 → B)
    (point : maximalIdeal B = Ideal.span (Set.range (displacement a x))) :
    ∀ i, coordinates a x i ∈ maximalIdeal B := by
  intro i
  by_cases h : i = 0
  · subst i
    rw [point]
    simpa [coordinates,displacement,cylinderPoint,cylinderPolynomials] using
      (Ideal.subset_span (Set.mem_range_self (f := displacement a x) 0))
  simpa only [coordinates,if_neg h] using moving_normals_centered x a point i

theorem constant_unit {v : Fin 17 → B} (center : ∀ i, v i ∈ maximalIdeal B)
    {p : Poly 17} (nonzero : MvPolynomial.constantCoeff p ≠ 0) : IsUnit (aeval v p) := by
  have diff := polynomial_readings_congr (maximalIdeal B) v (fun _ => 0)
    (fun i => by simpa using center i) p
  rw [aeval_zero'] at diff
  by_contra bad
  have mem : aeval v p ∈ maximalIdeal B := (mem_maximalIdeal _).mpr bad
  have c := (maximalIdeal B).sub_mem mem diff
  rw [sub_sub_cancel] at c
  exact (mem_maximalIdeal _).mp c ((isUnit_iff_ne_zero.mpr nonzero).map (algebraMap ℂ B))

theorem germ_specialize {T : Type*} [CommRing T] (q : B →+* T)
    {v : Fin 17 → B} (center : ∀ i, v i ∈ maximalIdeal B)
    {K : Ideal (Poly 17)} {J : Ideal T} (le : K.map (q.comp (aeval v).toRingHom) ≤ J)
    {p : Poly 17} (mem : germ K p) : q (aeval v p) ∈ J := by
  obtain ⟨d,unit,hd⟩ := mem
  apply (J.unit_mul_mem_iff_mem ((constant_unit center unit).map q)).mp
  rw [← map_mul,← map_mul]
  exact le (Ideal.mem_map_of_mem _ hd)

end
end Ericksen.AppendixJ.Section
