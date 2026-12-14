import AppendixJ.PlusShear
import AppendixJ.PlusSquares

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a t : ℂ}

theorem transported (a : ℂ) (ct : Chart s u t) :
    (bind₁ (shear a t) (bind₁ (tangent s u t) (ninthRow s u t)),
      C (beta s u t)*X 3^2) ∈ compatible (stageThree a) := by
  obtain ⟨q,h,v⟩ := compare_plane ct
  refine agree (q := bind₁ (shear a t) q) ?_ ?_ ?_
  · rw [← aeval_eq_bind₁]
    exact h.2.1.aeval _ (shear_linear a t)
  · rw [← map_sub,← aeval_eq_bind₁]
    exact order_eval (shear_variables a t) h.2.2
  · have e := carry_plane a t v
    rw [Ideal.mem_comap,map_sub,map_mul,map_pow,bind₁_X_right,bind₁_C_right,
      show shear a t 3 = X 3 from rfl] at e
    exact e

theorem plane_jet (c : Domain s u a) (loss : r s u a = -1) :
    ∃ q ∈ jets s u a, q-C (beta s u a)*X 3^2 ∈ stageThree a := by
  have b : ContinuousAt (beta s u) a := by unfold beta ell; fun_prop
  have h := ninth_row s u a
  have reg := Family.bind (x := shear a) (shear_family c.nz) (h.pullback c)
  obtain ⟨q,hom,val,eq⟩ := compare_at reg ((Family.scalar b).mul (Family.fixed (X 3^2)))
    (I := stageThree a) (c.near.mono fun _ ct => transported a ct)
  rw [shear_center] at val
  obtain ⟨high,zero⟩ := h.limit c (d := 2) (fun _ ct => (compare_plane ct).choose_spec.1.1)
  refine ⟨q,⟨hom,⟨_,h.member,high,hom,val⟩,unit_germ ?_⟩,eq⟩
  have small : aeval cut (ninthRow s u a) ∈ ambient s u a ⊔ vars 17 * transverse^2 := by
    rw [aeval_eq_bind₁,h.fixed]
    exact zero
  rw [← aeval_eq_bind₁]
  exact on_graph (tangent s u a) (centered s u a) transverse_le cut_mem
    seven_normal (moving_graph c loss) high small val

/-- Five squares at G₊ without cutting z₁₅. No hypothesis on a
quartic denominator or on the progression is used here. -/
def planeReadings (a : ℂ) : Fin 5 → Poly 7 := ![X 5,X 1,W,L a,X 3]

theorem five_squares (c : Domain s u a) (loss : r s u a = -1) :
    PowerWitness (jets s u a) (planeReadings a) (fun _ => 2) := by
  intro j
  let I := Ideal.span (jets s u a ∪ planeReadings a '' {i | i < j})
  have inc : jets s u a ⊆ I := fun _ hf => Ideal.subset_span (Or.inl hf)
  have old (i : Fin 5) (lt : i < j) : planeReadings a i ∈ I :=
    Ideal.subset_span (Or.inr ⟨i,lt,rfl⟩)
  change planeReadings a j ^ 2 ∈ I
  fin_cases j
  · exact first_square c loss inc
  · exact (middle_squares c loss inc (old 0 (by decide))).1
  · exact (middle_squares c loss inc (old 0 (by decide))).2.1
  · obtain ⟨q,h,v⟩ := specialize_jet c loss (side_row s u a) (side_family s u c.nz)
      (fun _ e => compare_side e)
    have z : X 5 ∈ I := old 0 (by decide)
    exact remove (stageTwo_le z (old 1 (by decide)) (middle_squares c loss inc z).2)
      (inc h) v c.factors.2
  · have w : W ∈ I := old 2 (by decide)
    have l : L a ∈ I := old 3 (by decide)
    have t : T a ∈ I := by
      rw [show T a = W-L a by unfold T W L; ring]
      exact I.sub_mem w l
    obtain ⟨q,h,v⟩ := plane_jet c loss
    exact remove (stageThree_le (old 0 (by decide)) (old 1 (by decide)) l t)
      (inc h) v (beta_ne c)

theorem to_plane (c : Domain s u a) (loss : r s u a = -1) (v : Fin 7 → ℂ)
    (zero : ∀ p ∈ jets s u a, eval v p = 0) : v = collisionPlane a (v 0) (v 6) := by
  have h := readings_vanish (five_squares c loss) v zero
  have v1 : v 1 = 0 := by simpa [planeReadings] using h 1
  have v3 : v 3 = 0 := by simpa [planeReadings] using h 4
  have v5 : v 5 = 0 := by simpa [planeReadings] using h 0
  have v4 : v 4 = -(1/(2*a)*v 6) := eq_neg_of_add_eq_zero_left
    (by simpa [planeReadings,L] using h 3)
  have v2 : v 2 = -v 4 := eq_neg_of_add_eq_zero_left
    (by simpa [planeReadings,W] using h 2)
  funext i
  fin_cases i <;> simp [collisionPlane,v1,v3,v5,v2,v4]

end
end Ericksen.AppendixJ.Plus
