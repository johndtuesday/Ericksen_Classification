import AppendixJ.PlusValues
import AppendixJ.PlusBinary
import AppendixJ.PlusRoot

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot IsLocalRing Jet
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
local notation "R" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ} (c : Domain s u a) (loss : r s u a = -1)
    (data : BinaryTest s u a)
include c loss data

section
variable {B : Type*} [CommRing B] [Algebra ℂ B] [IsLocalRing B] [IsNoetherianRing B]

theorem binary_nilpotent (z : Fin 17 → B) (center : Ideal.span (Set.range z) ≤ maximalIdeal B)
    (kill : fullSystem s u a ≤ RingHom.ker (aeval z)) (angle : z 0 = 0) (scale : z 1 = 0)
    (cut : z 4 = 0) : IsNilpotent (Ideal.span (Set.range z)) := by
  obtain ⟨G,e,test⟩ := data
  obtain ⟨P,det,lin⟩ := free_estimate center kill G
  have gen := section_free_generate collisionSlots z angle scale
    (by simp [measurement,collisionSlots,cut]) (by simp [measurement,collisionSlots,angle])
    P det lin
  apply normal_nilpotent_of_homogeneous_rows _ _ gen (jets s u a ∪ quartics G) _
    (plane_isolated c loss G test)
  have mem (i) : z i ∈ Ideal.span (Set.range z) := Ideal.subset_span (Set.mem_range_self i)
  rintro p (hp|hp)
  · exact ⟨2,hp.1,G.error mem kill center (fixed_jet G e hp)⟩
  · exact ⟨4,hp.1,G.error mem kill center hp.2⟩

theorem binary_layer (x : Fin 17 → B)
    (point : maximalIdeal B = Ideal.span (Set.range (displacement a x)))
    (zero : ∀ i, aeval x (Jet.ambient (ascending s u) i) = 0) :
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
  obtain ⟨e,he⟩ := binary_nilpotent c loss data (q ∘ z) ((centered_image x point).trans small)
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
attribute [local instance] RingHom.ker_isPrime

theorem binary_bound {I : Ideal R} [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  let B := Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit))
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing
    (RingHom.ker (sectionEvaluation I a hit)).primeCompl _ inferInstance
  have v := binary_layer c loss data _ (section_point_generators I a hit) (localized inc hit)
  have small := lifted_layer_dimension v
  simpa using affine_trdeg_of_closed_point (sectionEvaluation I a hit) 3 (by simpa using small)

omit c loss data in
theorem at_collision (spec : Angle.Simple s u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) :
    Domain s u a ∧ r s u a = -1 := by
  apply positive_root spec
  rw [Third.progression_value spec (by exact_mod_cast eq),← neg_div]
  exact (eq_div_iff spec.u0).mpr (by rwa [mul_comm])

end
end Ericksen.AppendixJ.Plus
