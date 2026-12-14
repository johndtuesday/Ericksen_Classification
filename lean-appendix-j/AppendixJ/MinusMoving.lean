import AppendixJ.MinusTaylor

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Section Sweep
open Pivot (ratio gap)
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
local notation "P" => MvPolynomial (Fin 17) ℂ

def free (on : Bool) := normal ∘ (Minus.layout on).slots.free

def ambient (on : Bool) (s u a : ℂ) := ideal on a (source s u)

variable (on : Bool) {s u a : ℂ} (c : Domain s u a) (t : First s u)
include c t

theorem pivot_order (i : Fin 214) (hi : pivot i) :
    aeval normal (slope (C a) (C (gap s u)) (C (Pivot.scale s u)) (C (ratio s u))
      (C (a^2)) X i) ∈ ambient on s u a ⊔ vars 17 * transverse := by
  have e := t a i (Or.inl hi)
  have row := central (g := fun _ => source s u i) (d := 1) (raw_lift on a (source s u) i)
    (fun b => by rw [pow_one]; exact constant_order (t b i (Or.inl hi)).1)
  rw [pow_one] at row
  have err := first_order (l := slope (C a) (C (gap s u)) (C (Pivot.scale s u))
    (C (ratio s u)) (C (a^2)) X i) e.1 (fun z => by
      rw [e.2,slope_eval,diff,c.inv])
  have q := order_eval normal_mem err
  rw [map_sub,pow_two] at q
  have sm : transverse*transverse ≤ ambient on s u a ⊔ vars 17 * transverse :=
    (mul_le_mul' transverse_le le_rfl).trans le_sup_right
  simpa only [sub_sub_cancel] using
    (ambient on s u a ⊔ vars 17 * transverse).sub_mem row (sm q)

theorem moving_graph (i : Fin 17) :
    normal i - aeval (free on) (tangent on a (gap s u) (ratio s u) i) ∈
      ambient on s u a ⊔ vars 17 * transverse := by
  let K := ambient on s u a ⊔ vars 17 * transverse
  let q := Ideal.Quotient.mk K
  let part := (Minus.layout on).slots
  have cut (p : P) (hp : p ∈ ({normal 1,measurement part.first normal,
      measurement part.second normal} : Set P)) : q p = 0 := by
    have sub : Ideal.span {normal 1,measurement part.first normal,
        measurement part.second normal} ≤ K := le_sup_right.trans le_sup_left
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (sub (Ideal.subset_span hp))
  have read (d : NormalCut) (h : q (measurement d normal) = 0) :
      measurement d (q ∘ normal) = 0 := by simpa [measurement] using h
  have unit (x : ℂ) (hx : x ≠ 0) : IsUnit (q (C x)) :=
    ((isUnit_iff_ne_zero.mpr hx).map C).map q
  have two : IsUnit (2 : P ⧸ K) := by simpa [map_ofNat] using unit 2 (by norm_num)
  have plus := unit _ c.data.jp
  simp only [map_add,map_one] at plus
  have loss := congrArg (fun x : ℂ => q (C x)) c.loss
  simp only [map_mul,map_pow,map_one] at loss
  have h := after_cuts on (z := q ∘ normal) two (unit _ c.nz) (unit _ c.data.hm)
    (unit _ c.scale_ne) plus loss (fun j hj => by
      have w : q (aeval normal (slope (C a) (C (gap s u)) (C (Pivot.scale s u))
          (C (ratio s u)) (C (a^2)) X j)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (pivot_order on c t j hj)
      rw [slope_map,map_pow,map_pow] at w
      exact w)
    (map_zero q) (cut _ (by simp [part])) (read _ (cut _ (by simp [part]))) (read _ (cut _ (by simp [part])))
  apply Ideal.Quotient.eq.mp
  change q _ = q _
  rw [project]
  exact congrFun h i

theorem solved (i : Fin 6) :
    germ (ambient on s u a ⊔ (Ideal.span (Set.range (free on)) ⊔ vars 17 * transverse))
      (normal ((Minus.layout on).slots.solved i)) := by
  let j := (Minus.layout on).slots.solved i
  let R := Ideal.span (Set.range (free on))
  let H := ambient on s u a ⊔ (R ⊔ vars 17 * transverse)
  have e : ambient on s u a ⊔ vars 17 * transverse ≤ H :=
    sup_le le_sup_left (le_sup_right.trans le_sup_right)
  have g : R ≤ H := le_sup_left.trans le_sup_right
  have mem (k) : free on k ∈ R := Ideal.subset_span (Set.mem_range_self k)
  apply unit_germ
  simpa only [sub_add_cancel] using H.add_mem (e (moving_graph on c t j))
    (g (centered_eval mem (centered on a (gap s u) (ratio s u) j)))

end
end Ericksen.AppendixJ.Minus
