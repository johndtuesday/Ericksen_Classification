import AppendixJ.MinusSolve
import AppendixJ.RelativePolynomial

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 9000
local notation "Q" => MvPolynomial (Fin 7) ℂ
local notation "P" => MvPolynomial (Fin 17) ℂ

def tangent (on : Bool) (a m p : ℂ) := graph on (C a) (C m) (C p) (X : Fin 7 → Q)

theorem linear (on : Bool) (a m p : ℂ) (i : Fin 17) :
    (tangent on a m p i).IsHomogeneous 1 := by
  have hc (b : ℂ) {x : Q} (h : x.IsHomogeneous 1) :
      (C b*x).IsHomogeneous 1 := (isHomogeneous_C _ _).mul h
  have hn {x : Q} (h : x.IsHomogeneous 1) : (-x).IsHomogeneous 1 := by
    simpa using (isHomogeneous_zero (Fin 7) ℂ 1).sub h
  have hx (k : Fin 7) := isHomogeneous_X ℂ k
  have w : ((if on then X 4 else X 1) : Q).IsHomogeneous 1 := by split <;> apply hx
  have q : ((3:Q)*C a*(if on then X 4 else X 1)+X 5+X 6).IsHomogeneous 1 := by
    rw [show (3:Q) = C 3 by rw [map_ofNat],← map_mul]
    exact ((hc _ w).add (hx _)).add (hx _)
  fin_cases i
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_zero _ _ _
  · change ((if on then -X 6 else X 4) : Q).IsHomogeneous 1
    split
    · exact hn (hx _)
    · exact hx _
  · exact hn (hc p (((hc a (hx _)).add (hc a q)).add
      (hc m (((hx _).add w).add (hc a (hx _))))))
  · exact hx _
  · exact ((isHomogeneous_C _ p).mul (isHomogeneous_C _ a)).mul (hx _)
  · exact hx _
  · exact hx _
  · exact hx _
  · exact hx _
  · exact q
  · exact w
  · exact ((isHomogeneous_C _ p).mul (isHomogeneous_C _ a)).mul (hx _)
  · exact isHomogeneous_zero _ _ _
  · exact hx _
  · exact hx _
  · exact isHomogeneous_zero _ _ _

theorem centered (on : Bool) (a m p : ℂ) (i : Fin 17) :
    tangent on a m p i ∈ vars 7 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have z (k : Fin 7) : Ideal.Quotient.mk (vars 7) (X k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k))
  cases on <;> fin_cases i <;> simp [tangent,graph,z]

theorem evaluate (on : Bool) (a m p : ℂ) (x : Fin 7 → ℂ) :
    eval x ∘ tangent on a m p = graph on a m p x := by
  funext i
  cases on <;> fin_cases i <;> simp [tangent,graph,map_ofNat]

theorem project {B : Type} [CommRing B] (q : P →+* B) (on : Bool) (a m p : ℂ)
    (x : Fin 7 → P) (i : Fin 17) :
    q (aeval x (tangent on a m p i)) =
      graph on (q (C a)) (q (C m)) (q (C p)) (q ∘ x) i := by
  cases on <;> fin_cases i <;> simp [tangent,graph,map_ofNat,aeval_eq_bind₁]

theorem slope_map {B : Type} [CommRing B] (q : P →+* B) (a m h p v : ℂ)
    (x : Fin 17 → P) (i : Fin 214) :
    q (aeval x (slope (C a) (C m) (C h) (C p) (C v) X i)) =
      slope (q (C a)) (q (C m)) (q (C h)) (q (C p)) (q (C v)) (q ∘ x) i := by
  unfold slope
  split <;> simp [map_ofNat,aeval_eq_bind₁]

theorem slope_eval (a m h p v : ℂ) (x : Fin 17 → ℂ) (i : Fin 214) :
    eval x (slope (C a) (C m) (C h) (C p) (C v) X i) = slope a m h p v x i := by
  unfold slope
  split <;> simp [map_ofNat]

end
end Ericksen.AppendixJ.Minus
