import AppendixJ.RelativePolynomial

namespace Ericksen.AppendixJ.Section
open MvPolynomial IsLocalRing
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

variable {n m r : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]
  (x : Fin 17 → B) (a : ℂ) (c : NormalSection n m) {rows : Fin r → Poly 17}

def along (x : Fin 17 → B) (a : ℂ) (c : NormalSection n m) :=
  (Ideal.Quotient.mk (sectionIdeal c x)).comp (aeval (R := ℂ) (coordinates a x)).toRingHom

local notation "q" => Ideal.Quotient.mk (sectionIdeal c x)
local notation "z" => q ∘ movingNormals x

theorem along_normal (i : Fin 17) : along x a c (normal i) = (z) i := by
  change q (aeval (coordinates a x) (normal i)) = _
  rw [normal_eval]; rfl

theorem along_transverse :
    transverse.map (along x a c) = Ideal.span (Set.range (z)) := by
  rw [transverse,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun f => Ideal.span (Set.range f)) (funext (along_normal x a c))

theorem along_free :
    (Ideal.span (Set.range (normal ∘ c.slots.free))).map (along x a c) =
      Ideal.span (Set.range ((z) ∘ c.slots.free)) := by
  rw [Ideal.map_span,← Set.range_comp]
  exact congrArg (fun f => Ideal.span (Set.range f))
    (funext fun i => along_normal x a c (c.slots.free i))

theorem along_polynomial (p : Poly m) :
    along x a c (bind₁ (normal ∘ c.slots.free) p) =
      aeval ((z) ∘ c.slots.free) p := by
  let F := (Ideal.Quotient.mkₐ ℂ (sectionIdeal c x)).comp
    (aeval (R := ℂ) (coordinates a x))
  have e : F = aeval (fun i => F (X i)) := aeval_unique F
  change F _ = _
  rw [e,aeval_bind₁]
  have k : (fun i => aeval (fun j => F (X j)) ((normal ∘ c.slots.free) i)) =
      (z) ∘ c.slots.free := by
    funext i
    rw [← e]
    exact along_normal x a c (c.slots.free i)
  rw [k]

theorem along_kills (zero : ∀ i, aeval x (rows i) = 0) :
    (movingIdeal a rows c).map (along x a c) ≤ ⊥ := by
  rw [Ideal.map_le_iff_le_comap]
  have cut (i : NormalCut) (h : measurement i (movingNormals x) ∈ sectionIdeal c x) :
      measurement i normal ∈ Ideal.comap (along x a c) (⊥ : Ideal _) := by
    change along x a c (measurement i normal) = 0
    rw [← measurement_map,show along x a c ∘ normal = (z) from funext (along_normal x a c),
      measurement_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  apply sup_le
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change q (aeval (coordinates a x) (bind₁ (chart a) (rows i))) = 0
    rw [aeval_bind₁,show (fun i => aeval (coordinates a x) (chart a i)) = x from
      funext (chart_eval x a),zero,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ (rfl | rfl | rfl)
    · change along x a c (normal 1) = 0
      rw [along_normal]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    · exact cut _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact cut _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _))))

variable [IsLocalRing B]
theorem along_maximal (point : maximalIdeal B = Ideal.span (Set.range (displacement a x))) :
    (vars 17).map (along x a c) ≤ (maximalIdeal B).map q := by
  have h := centered_map (coordinates_centered x point)
  have le := Ideal.map_mono (f := q) h
  change Ideal.map q (Ideal.map (aeval (R := ℂ) (coordinates a x)).toRingHom (vars 17)) ≤ _ at le
  rw [Ideal.map_map] at le
  exact le

/-- This application of the moving equations keeps the angular
displacement in the maximal ideal and out of the normal ideal. -/
theorem relative_section (point : maximalIdeal B = Ideal.span (Set.range (displacement a x)))
    (zero : ∀ i, aeval x (rows i) = 0) (data : RelativeData (movingIdeal a rows c) c) :
    RowsAtSection c x := by
  obtain ⟨lin,Q,powers,eq⟩ := data
  have annihilate := along_kills x a c zero
  have center := coordinates_centered x point
  have maxle := along_maximal x a c point
  refine ⟨⟨1,by simp,?_⟩,Q,powers,?_⟩
  · intro i
    rw [Matrix.one_mulVec]
    change (z) (c.slots.solved i) ∈ _
    rw [← along_normal x a c]
    refine germ_specialize q center ?_ (lin i)
    change Ideal.map (along x a c) _ ≤ _
    rw [Ideal.map_sup,Ideal.map_sup,Ideal.map_mul,along_transverse,along_free]
    exact sup_le (annihilate.trans bot_le) (sup_le_sup le_rfl (mul_le_mul' maxle le_rfl))
  · intro p hp
    refine ⟨(eq p hp).1,?_⟩
    rw [← along_polynomial x a c]
    refine germ_specialize q center ?_ (eq p hp).2
    change Ideal.map (along x a c) _ ≤ _
    rw [Ideal.map_sup,Ideal.map_mul,Ideal.map_pow,along_transverse]
    exact sup_le (annihilate.trans bot_le) (mul_le_mul' maxle le_rfl)

end
end Ericksen.AppendixJ.Section
