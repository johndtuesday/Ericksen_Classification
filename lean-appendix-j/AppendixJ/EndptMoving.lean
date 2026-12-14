import AppendixJ.EndptGraph
import AppendixJ.EndptPivot
import AppendixJ.EndptLift
import AppendixJ.EndptEntry

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

open Sweep
def free (c : Cut) := normal ∘ (layout c).slots.free
def firstIdeal (c : Cut) (s u : ℂ) := ambient c s u ⊔ vars 17 * Section.transverse
variable (c : Cut) {s u : ℂ}

theorem slope_mem {i : Fin 214} {l : P} {b : ℂ} (nz : b ≠ 0)
    (zero : ∀ a, atC a (Minus.source s u i) = 0)
    (read : ∀ z, varC 0 z (Minus.source s u i) = b * eval z l) :
    aeval normal l ∈ firstIdeal c s u := by
  have row := Minus.central (g := fun _ => Minus.source s u i) (d := 1) (raw_lift c s u i)
    (fun a => by rw [pow_one]; exact Minus.constant_order (zero a))
  rw [pow_one] at row
  have err := Minus.first_order (l := C b * l) (zero 0) (fun z => by rw [read,map_mul,eval_C])
  have t := order_eval normal_mem err
  rw [map_sub,pow_two] at t
  have sm : Section.transverse*Section.transverse ≤ firstIdeal c s u :=
    (mul_le_mul' transverse_le le_rfl).trans le_sup_right
  have v := (firstIdeal c s u).sub_mem row (sm t)
  rw [sub_sub_cancel,map_mul,aeval_C] at v
  exact ((firstIdeal c s u).unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr nz).map C)).mp v

variable (spec : Angle.Simple s u)
include spec

theorem pivots :
    normal 5 ∈ firstIdeal c s u ∧ normal 7 + normal 11 ∈ firstIdeal c s u ∧
    normal 8 - C (half s u)*normal 13 ∈ firstIdeal c s u ∧
    normal 10 - (normal 14 + normal 15) ∈ firstIdeal c s u ∧
    normal 12 ∈ firstIdeal c s u := by
  have d := Minus.coordinates spec
  have mn := d.hm
  have pn := d.hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := slope_mem c (s := s) (u := u) (i := 40) (l := X 5) (b := -2*(ratio s u)⁻¹)
      (by exact mul_ne_zero (by norm_num) (inv_ne_zero pn)) (fun a => (Minus.seed40 spec a).1) (fun z => by
        rw [(Minus.seed40 spec 0).2]
        simp [Minus.diff,Minus.slope,half]
        all_goals ring)
    simpa [aeval_eq_bind₁] using h
  · have h := slope_mem c (s := s) (u := u) (i := 0) (l := X 7 + X 11) (b := -4*gap s u)
      (by exact mul_ne_zero (by norm_num) mn) (fun a => (Minus.lower0 spec a).1) (fun z => by
        rw [(Minus.lower0 spec 0).2]
        simp [Minus.diff,Minus.slope,half]
        all_goals ring)
    simpa [aeval_eq_bind₁] using h
  · have h := slope_mem c (s := s) (u := u) (i := 55) (l := X 8 - C (half s u)*X 13) (b := 4*u/s)
      (by exact div_ne_zero (mul_ne_zero (by norm_num) spec.u0) spec.s0) (fun a => (pivot55 spec a).1) (fun z => by
        rw [central55 spec]
        simp [Minus.diff,Minus.slope,half])
    simpa [aeval_eq_bind₁] using h
  · have h := slope_mem c (s := s) (u := u) (i := 18) (l := X 10 - (X 14 + X 15)) (b := 4*gap s u)
      (by exact mul_ne_zero (by norm_num) mn) (fun a => (Minus.seed18 spec a).1) (fun z => by
        rw [(Minus.seed18 spec 0).2]
        simp [Minus.diff,Minus.slope,half]
        all_goals ring)
    simpa [aeval_eq_bind₁] using h
  · have h := slope_mem c (s := s) (u := u) (i := 52) (l := X 12) (b := 2*(ratio s u)⁻¹)
      (by exact mul_ne_zero (by norm_num) (inv_ne_zero pn)) (fun a => (Minus.seed52 spec a).1) (fun z => by
        rw [(Minus.seed52 spec 0).2]
        simp [Minus.diff,Minus.slope,half])
    simpa [aeval_eq_bind₁] using h

theorem moving_graph (i : Fin 17) :
    normal i - aeval (free c) (tangent c (half s u) i) ∈
      ambient c s u ⊔ vars 17 * Section.transverse := by
  let K := firstIdeal c s u
  let q := Ideal.Quotient.mk K
  let part := (layout c).slots
  have cut (p : P) (hp : p ∈ ({normal 1,measurement part.first normal,
      measurement part.second normal} : Set P)) : q p = 0 := by
    have sub : Ideal.span {normal 1,measurement part.first normal,
        measurement part.second normal} ≤ K := le_sup_right.trans le_sup_left
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (sub (Ideal.subset_span hp))
  have read (d : NormalCut) (h : q (measurement d normal) = 0) :
      measurement d (q ∘ normal) = 0 := by simpa [measurement] using h
  have zero {w : P} (e : w ∈ K) : q w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr e
  obtain ⟨b,d,e,f,g⟩ := pivots c spec
  have r := zero d
  have v := zero e
  have w := zero f
  rw [map_add] at r
  rw [map_sub,map_mul,sub_eq_zero] at v
  rw [map_sub,map_add,sub_eq_zero] at w
  have h := cuts c (z := q ∘ normal) (map_zero q) (cut _ (by simp [part]))
    (zero b) (eq_neg_of_add_eq_zero_left r) v w (zero g)
    (read _ (cut _ (by simp [part]))) (read _ (cut _ (by simp [part])))
  apply Ideal.Quotient.eq.mp
  change q _ = q _
  rw [project]
  exact congrFun h i

theorem solved (i : Fin 5) :
    germ (ambient c s u ⊔ (Ideal.span (Set.range (free c)) ⊔ vars 17 * Section.transverse))
      (normal ((layout c).slots.solved i)) := by
  let j := (layout c).slots.solved i
  let R := Ideal.span (Set.range (free c))
  let H := ambient c s u ⊔ (R ⊔ vars 17 * Section.transverse)
  have e : ambient c s u ⊔ vars 17 * Section.transverse ≤ H :=
    sup_le le_sup_left (le_sup_right.trans le_sup_right)
  have g : R ≤ H := le_sup_left.trans le_sup_right
  have mem (k) : free c k ∈ R := Ideal.subset_span (Set.mem_range_self k)
  apply unit_germ
  simpa only [sub_add_cancel] using H.add_mem (e (moving_graph c spec j))
    (g (centered_eval mem (centered c (half s u) j)))

end
end Ericksen.AppendixJ.Ends
