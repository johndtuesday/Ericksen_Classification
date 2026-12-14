import AppendixJ.PivotSecond
import AppendixJ.TiltPowers

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

def cutVar (i : Fin 17) : Poly 17 := if i = 0 ∨ i = 1 ∨ i = 4 then 0 else X i

theorem restrict_mem {s u : ℝ} {a : ℂ} {p : Poly 17} (h : p ∈ shortSystem s u a) :
    bind₁ cutVar p ∈ shortSystem s u a := by
  have near (i) : cutVar i - X i ∈ cuts := by
    rw [cutVar]
    split_ifs with e
    · rw [zero_sub,Ideal.neg_mem_iff]
      apply Ideal.subset_span
      rcases e with rfl|rfl|rfl <;> simp
    · simp
  have q := polynomial_readings_congr cuts cutVar X near p
  rw [aeval_eq_bind₁,aeval_X_left,AlgHom.id_apply] at q
  simpa using (shortSystem s u a).add_mem (cuts_le _ _ _ q) h

/-- Subtract the seven linear pivots before pulling back along the
tangent graph. The weights have to cancel on the full cut. -/
def corrected (s u : ℝ) (a : ℂ) (w : Fin 214 → Fin 7 → ℂ) (i : Fin 214) : Poly 17 :=
  bind₁ cutVar (raw s u a i - ∑ j, C (w i j)*raw s u a (selected j))

def indices : Set (Fin 214) := {156,51,55,178} ∪ Set.range five
def cubicIndices : Fin 6 → Fin 214 := ![32,35,53,80,113,192]

def combine (p : Fin 214 → Poly 17) (c : Fin 6 → ℂ) (l n : ℂ) :=
  (∑ i, C (c i)*p (cubicIndices i)) - (C l*X 2+C n*X 15)*p 55

variable {s u : ℝ} {a : ℂ} {w : Fin 214 → Fin 7 → ℂ}

theorem corrected_mem (s u : ℝ) (a : ℂ) (w : Fin 214 → Fin 7 → ℂ) (i : Fin 214) :
    corrected s u a w i ∈ shortSystem s u a :=
  restrict_mem ((shortSystem s u a).sub_mem (raw_mem s u a i)
    ((shortSystem s u a).sum_mem fun j _ =>
      (shortSystem s u a).mul_mem_left _ (raw_mem s u a (selected j))))

theorem combine_mem (c : Fin 6 → ℂ) (l n : ℂ) :
    combine (corrected s u a w) c l n ∈ shortSystem s u a :=
  (shortSystem s u a).sub_mem ((shortSystem s u a).sum_mem fun _ _ =>
    (shortSystem s u a).mul_mem_left _ (corrected_mem _ _ _ _ _))
    ((shortSystem s u a).mul_mem_left _ (corrected_mem _ _ _ _ _))

/-- A coefficient check in the full seven-variable space. -/
def agrees (Z : Fin 17 → Poly 7) (p : Poly 17) (d : ℕ) (q : Poly 7) : Prop :=
  p ∈ Section.vars 17^2 ∧ q.IsHomogeneous d ∧ bind₁ Z p - q ∈ Section.vars 7^(d+1)

structure Quadratics (s u : ℝ) (a : ℂ) (w : Fin 214 → Fin 7 → ℂ)
    (q : Fin 214 → Poly 7) : Prop where
  check : ∀ i ∈ indices, agrees (tangent s u a) (corrected s u a w i) 2 (q i)
  table : Table s u a q

variable {q : Fin 214 → Poly 7} (G : Reduction (pivotIdeal s u a) collisionSlots.free)
    (gt : G.tangent = tangent s u a) (Q : Quadratics s u a w q)
include gt Q

theorem Quadratics.entry {i : Fin 214} (hi : i ∈ indices) :
    (q i).IsHomogeneous 2 ∧ q i ∈ (enlarge G).jet 1 := by
  obtain ⟨high,hom,val⟩ := Q.check i hi
  refine ⟨hom, (enlarge G).discard 1 ((enlarge G).generator 1
    (corrected_mem s u a w i) high) ?_⟩
  rw [graph_one,show (enlarge G).tangent = tangent s u a from gt]
  exact val

theorem Quadratics.all {p : Poly 7} (hp : p ∈ listQ q) :
    p.IsHomogeneous 2 ∧ p ∈ (enlarge G).jet 1 := by
  rcases hp with (rfl|rfl|rfl|rfl) | ⟨i,rfl⟩
  · exact Q.entry G gt (i := 156) (Or.inl (by simp))
  · exact Q.entry G gt (i := 51) (Or.inl (by simp))
  · exact Q.entry G gt (i := 55) (Or.inl (by simp))
  · exact Q.entry G gt (i := 178) (Or.inl (by simp))
  · exact Q.entry G gt (i := five i) (Or.inr (Set.mem_range_self _))

end
end Ericksen.AppendixJ.Pivot
