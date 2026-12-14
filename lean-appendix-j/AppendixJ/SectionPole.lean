import AppendixJ.SectionTranslate
import AppendixJ.CollisionPoles

namespace Ericksen.AppendixJ.Section
open MvPolynomial IsLocalRing
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 210000

/-- An alternative to specializing the integral model. Work directly
at a characteristic-zero pole. Only the pure sixth powers are needed. -/
def PoleData (K : Ideal (Poly 17)) : Prop :=
  ∃ G : Reduction K collisionSlots.free, ∃ Q : Set (Poly 7),
    (∀ q ∈ Q, q.IsHomogeneous 4 ∧ q ∈ G.jet 3) ∧
    ∀ i, X i ^ 6 ∈ Ideal.span Q

theorem sixth_powers {Q : Set (Poly 7)} (powers : ∀ i, X i ^ 6 ∈ Ideal.span Q)
    (v : Fin 7 → ℂ) (zero : ∀ p ∈ Q, eval v p = 0) : v = 0 := by
  have inc : Ideal.span Q ≤ RingHom.ker (eval v) := Ideal.span_le.mpr fun p hp => zero p hp
  funext i
  have t := RingHom.mem_ker.mp (inc (powers i))
  simpa using t

variable {B : Type*} [CommRing B] [Algebra ℂ B] [IsLocalRing B] [IsNoetherianRing B]

theorem PoleData.nilpotent {K : Ideal (Poly 17)} (data : PoleData K)
    (z : Fin 17 → B) (center : Ideal.span (Set.range z) ≤ maximalIdeal B)
    (kill : K ≤ RingHom.ker (aeval z)) (angle : z 0 = 0) (scale : z 1 = 0)
    (cut : z 4 = 0) : IsNilpotent (Ideal.span (Set.range z)) := by
  obtain ⟨G,Q,quart,span⟩ := data
  obtain ⟨P,det,lin⟩ := free_estimate center kill G
  have gen := section_free_generate collisionSlots z angle scale
    (by simp [measurement,collisionSlots,cut]) (by simp [measurement,collisionSlots,angle])
    P det lin
  apply normal_nilpotent_of_homogeneous_rows _ _ gen Q _ (sixth_powers span)
  intro p hp
  exact ⟨4,(quart p hp).1,G.error (fun i => Ideal.subset_span (Set.mem_range_self i))
    kill center (quart p hp).2⟩

/-- No residue-field object is used here. Nilpotence in the cut gives
a layer in the ambient local ring. Its degree need not be six. -/
theorem pole_layer {n : ℕ} {a : ℂ} {rows : Fin n → Poly 17} (x : Fin 17 → B)
    (point : maximalIdeal B = Ideal.span (Set.range (displacement a x)))
    (zero : ∀ i, aeval x (rows i) = 0) (data : PoleData (fixedIdeal a rows)) :
    LiftedLayer B := by
  let z := displacement a x
  let K := collisionIdeal z
  let T := B ⧸ K
  let q := Ideal.Quotient.mk K
  have through : K ≤ maximalIdeal B := by
    rw [point]
    apply Ideal.span_mono
    rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  haveI : Nontrivial T := Ideal.Quotient.nontrivial
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top through)
  letI := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have small : (maximalIdeal B).map q ≤ maximalIdeal T :=
    Ideal.map_le_iff_le_comap.mpr (eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)).symm.le
  have vanish (i : Fin 17) (hi : z i ∈ ({z 0,z 1,z 4} : Set B)) : (q ∘ z) i = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hi)
  obtain ⟨e,he⟩ := data.nilpotent (q ∘ z) ((centered_image x point).trans small)
    (fixed_vanish x zero) (vanish 0 (by simp)) (vanish 1 (by simp)) (vanish 4 (by simp))
  refine ⟨z 0,z 1,z 4,e,through,le_sup_of_le_left ?_⟩
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have eq : (maximalIdeal B ^ e).map q = ⊥ := by
    rw [Ideal.map_pow,point,Ideal.map_span,← Set.range_comp]
    exact he
  have m := Ideal.mem_map_of_mem q hp
  rw [eq] at m
  exact m

end
end Ericksen.AppendixJ.Section
