import AppendixJ.ArcsNext
import AppendixJ.ArcsResult

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (Y Source Entry PivotGraph extend source)

theorem completed (b : Place s u a) (H : PivotGraph s u a)
    (i : Fin 21) (h : ¬ outstanding i) : Entry (extend H) i := by
  have coverage : ∀ i : Fin 21, ¬ outstanding i →
      (i.val ≤ 6 ∨ ¬ needed i) ∨ i = 10 ∨ i = 12 ∨ i = 15 ∨ i = 16 := by
    decide +kernel
  rcases coverage i h with h' | rfl | rfl | rfl | rfl
  · exact first_rows b H i h'
  · exact entry97 b H
  · exact entry130 b H
  · exact entry181 b H
  · exact entry182 b H

/-- The two lists are indexed by positions in the table. Both comparisons
are identities for every direction in the seven free coordinates. -/
structure OpenValues (H : PivotGraph s u a) : Prop where
  two : ∀ i, quadraticNeeded i → QuadValue H (source i)
  three : ∀ i, outstanding i → CubicValue H (source i)

theorem by_pieces (b : Place s u a) (H : PivotGraph s u a)
    (q : ∀ i, quadraticNeeded i → second (source i) = true)
    (c : ∀ i, outstanding i → Panels (source i)) : OpenValues H := by
  constructor
  · intro i h
    have sub : ∀ j : Fin 21, quadraticNeeded j → outstanding j := by decide +kernel
    exact checked_quad b H _ (plane_checks i (sub i h)).1 (q i h)
  · intro i h
    exact pieces_value b pivots_checked H _ (plane_checks i h).1 (all_cubic i) (c i h)

theorem compare_all (b : Place s u a) (H : PivotGraph s u a)
    (e : H.tangent = Pivot.tangent s u a) (r : OpenValues H) : Axial.Comparison s u a := by
  refine ⟨extend H,e,?_⟩
  intro i
  by_cases h : outstanding i
  · refine joined b H i (plane_checks i h) ?_ (r.three i h)
    by_cases m : quadraticNeeded i
    · exact r.two i m
    · exact known_quadratic b H i h m
  · exact completed b H i h

theorem on_one_graph (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1) :
    ∃ H : PivotGraph s u a, H.tangent = Pivot.tangent s u a ∧
      (∀ i, ¬ outstanding i → Entry (extend H) i) ∧
      (∀ i, outstanding i → PlaneValues H (source i)) ∧
      (∀ i, outstanding i → ¬ quadraticNeeded i → QuadValue H (source i)) ∧
      (OpenValues H → Plus.BinaryTest s u a) := by
  obtain ⟨c,loss⟩ := Plus.at_collision spec eq ua
  obtain ⟨H,e⟩ := Axial.pivot_graph c loss
  have b := position spec hu eq ua
  exact ⟨H,e,completed b H,planes b H,known_quadratic b H,
    fun r => Axial.binary_test hu ua (compare_all b H e r)⟩

theorem local_bound (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1) (H : PivotGraph s u a) (e : H.tangent = Pivot.tangent s u a)
    (r : OpenValues H)
    {I : Ideal (Poly 17)} [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 :=
  Axial.component_bound spec hu eq ua (compare_all (position spec hu eq ua) H e r) inc hit

theorem simple_square (hu : 0 < u) (ne : u ≠ 1) : Angle.Simple (↑(u^2 : ℝ)) (↑u) := by
  apply Angle.of_real (pow_pos hu 2) hu _ ne
  · intro h
    have z : u * (u-1) = 0 := by nlinarith
    exact ne (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hu.ne'))
  · intro h
    have z : (u+1) * (u-1) = 0 := by nlinarith
    exact ne (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by linarith)))

/-- The remaining arithmetic can be discharged before fixing a spectrum
or a root. No graph or ambient ideal occurs in these two hypotheses. -/
theorem collision_task
    (q : ∀ i, quadraticNeeded i → second (source i) = true)
    (c : ∀ i, outstanding i → Panels (source i)) : Axial.Task := by
  intro u hu ne a ua
  have spec := simple_square hu ne
  obtain ⟨d,loss⟩ := Plus.at_collision spec rfl ua
  obtain ⟨H,e⟩ := Axial.pivot_graph d loss
  have b := position spec hu rfl ua
  exact compare_all b H e (by_pieces b H q c)


end
end Ericksen.AppendixJ.ArcJet
