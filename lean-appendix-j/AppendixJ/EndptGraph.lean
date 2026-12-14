import AppendixJ.EndptPlane
import AppendixJ.SectionRows
import AppendixJ.RelativePolynomial

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 12000
local notation "Q" => MvPolynomial (Fin 8) ℂ
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {B : Type} [CommRing B]

/-- k is one half of the gap quotient (s-1)/(u-1). -/
def plane (k : B) (z : Fin 17 → B) : Fin 17 → B :=
  ![0,0,z 2,z 3,z 4,0,z 6,-z 11,k*z 13,z 9,z 14+z 15,z 11,0,z 13,z 14,z 15,z 16]

def graph (c : Cut) (k : B) (x : Fin 8 → B) :=
  plane k (fun i => sign c i * x (slot c i))

theorem cuts (c : Cut) {k : B} {z : Fin 17 → B}
    (h0 : z 0 = 0) (h1 : z 1 = 0) (h5 : z 5 = 0) (h7 : z 7 = -z 11)
    (h8 : z 8 = k*z 13) (h10 : z 10 = z 14+z 15) (h12 : z 12 = 0)
    (left : measurement (layout c).slots.first z = 0)
    (right : measurement (layout c).slots.second z = 0) :
    z = graph c k (z ∘ (layout c).slots.free) := by
  replace left := sub_eq_zero.mp left
  replace right := sub_eq_zero.mp right
  cases c <;> simp [layout,endpointFirst,endpointSecond,endpointThird,endpointGap,
    coordinateSection] at left right
  all_goals
    funext i
    fin_cases i <;> simp [graph,plane,layout,endpointFirst,endpointSecond,endpointThird,
      endpointGap,coordinateSection,sign,slot,h0,h1,h5,h7,h8,h10,h12,left,right]

def tangent (c : Cut) (k : ℂ) := graph c (C k) (X : Fin 8 → Q)

theorem linear (c : Cut) (k : ℂ) (i : Fin 17) :
    (tangent c k i).IsHomogeneous 1 := by
  have e (j : Fin 17) : ((sign c j : Q) * X (slot c j)).IsHomogeneous 1 := by
    rw [← map_intCast (C : ℂ →+* Q)]
    exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  have hn {x : Q} (h : x.IsHomogeneous 1) : (-x).IsHomogeneous 1 := by
    simpa using (isHomogeneous_zero (Fin 8) ℂ 1).sub h
  fin_cases i
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_zero _ _ _
  · exact e 2
  · exact e 3
  · exact e 4
  · exact isHomogeneous_zero _ _ _
  · exact e 6
  · exact hn (e 11)
  · exact (isHomogeneous_C _ _).mul (e 13)
  · exact e 9
  · exact (e 14).add (e 15)
  · exact e 11
  · exact isHomogeneous_zero _ _ _
  · exact e 13
  · exact e 14
  · exact e 15
  · exact e 16

theorem centered (c : Cut) (k : ℂ) (i : Fin 17) :
    tangent c k i ∈ vars 8 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have z (j : Fin 8) : Ideal.Quotient.mk (vars 8) (X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  fin_cases i <;> simp [tangent,graph,plane,z]

theorem evaluate_graph (c : Cut) (k : ℂ) (x : Fin 8 → ℂ) :
    eval x ∘ tangent c k = plane k (restrict c x) := by
  funext i
  fin_cases i <;> simp [tangent,graph,plane,restrict]

theorem project (q : P →+* B) (c : Cut) (k : ℂ) (x : Fin 8 → P) (i : Fin 17) :
    q (aeval x (tangent c k i)) = graph c (q (C k)) (q ∘ x) i := by
  fin_cases i <;> simp [tangent,graph,plane,aeval_eq_bind₁]

end
end Ericksen.AppendixJ.Ends
